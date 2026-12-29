# Quantum Powers · 量子交换矩阵的乘积空间与纯幂空间

设 $V$ 是一组矩阵张成的线性空间。任取 $m$ 个元素相乘，与只取一个元素的 $m$ 次幂，得到的两组矩阵能张成同一空间吗？当生成元满足 $XY=qYX$ 时，交换参数 $q$ 的阶如何影响这两个空间的维数？

本项目使用 Lean 4 和 Mathlib 证明维数公式、研究如何从维数序列恢复交换参数的阶，并用 Macaulay 数值判据刻画哪些中心维数序列可以由可逆矩阵实现。

| 阅读目标 | 入口 |
| --- | --- |
| 从两个可逆矩阵的维数公式入手 | [matrix_theorem4](QuantumPowers/Matrices.lean) |
| 计算多个生成元的维数并从有限数据恢复序列 | [propositionC](QuantumPowers/Hilbert.lean) · [finite_recovery](QuantumPowers/Stopping.lean) |
| 判定给定序列能否实现，包括可执行的有限检查 | [propositionD 与 propositionD_table](QuantumPowers/PropositionD.lean) |
| 查看全部模块及公理审计 | [QuantumPowers.lean](QuantumPowers.lean) · [Audit.lean](Audit.lean) |

定理编号沿用《从矩阵交换子到量子环面》与《从幂空间识别量子交换关系》。下表列出了结构定理和维数定理的证明入口。

## 证明索引

| 结论 | Lean 入口 |
| --- | --- |
| 定理 1 在交换子幂的核与像上分解，稳定像的维数满足阶数限制 | [commutator_split](QuantumPowers/Stable.lean) |
| 同时上三角化、交换子幂零与李代数可解等价 | [triangular_iff](QuantumPowers/Flags.lean) · [solvable_iff](QuantumPowers/Solvable.lean) |
| 平方为零时的几何判据与交换子稳定秩的全部可取值 | [square_zero_geometry、stable_ranks](QuantumPowers/Geometry.lean) |
| 定理 2 的多项式开根、循环基与标准形 | [polynomial_root](QuantumPowers/Roots.lean) · [clock_basis](QuantumPowers/Clock.lean) · [standard_form](QuantumPowers/Standard.lean) |
| 可逆解的不可约性与同时相似分类 | [simple_iff、simple_similarity](QuantumPowers/Simple.lean) |
| 二次关系的行列式判据、单项式的括号与迹、标准形的逆向构造 | [pencil_iff、pauli_bracket、trace_words、standard_converse](QuantumPowers/Consequences.lean) |
| 定理 3 的生成李代数、中心和两个维数公式 | [generated_lie](QuantumPowers/LieWords.lean) · [torus_ranks](QuantumPowers/Grading.lean) |
| 定理 3 的矩阵代数模型和零迹子空间 | [matrix_model](QuantumPowers/Blocks.lean) |
| 定理 4 在给定矩阵阶数下的全部高度 | [height_iff](QuantumPowers/Heights.lean) |
| 反交换平方分类、精确稳定起点和任意晚的分离 | [squares、sharp_tail、arbitrarily_late_gap](QuantumPowers/Pairs.lean) |
| 定理 5 的交错型秩、表示维数与反交换族上界 | [alternating_rank](QuantumPowers/Alternating.lean) · [representation_iff](QuantumPowers/Multiparameter.lean) · [theorem5、anti_iff、anti_max](QuantumPowers/Theorem5.lean) |
| 命题 A、B 的边界例子与双幂零块的最优界 | [boundaryA、boundaryB](QuantumPowers/Boundary.lean) · [sharp_nil](QuantumPowers/Sharp.lean) |
| 命题 A 的二次关系核与任意换基后的谱 | [relation_line、relation_spectrum](QuantumPowers/Relation.lean) |
| 命题 C 的首次分离及其如何退化到定理 4 | [first_separation、two_centers](QuantumPowers/Separation.lean) |
| 命题 C 的稳定值与最小正周期 | [many_tail](QuantumPowers/Asymptotic.lean) |
| 命题 C、D 合并后的双序列实现判据和五阶反例 | [profiles_iff、fifth_order](QuantumPowers/Profiles.lean) |

### 结构定理的表述

对满足 $XY=qYX$ 的有限维线性算子，设 $q\ne0,1$，记 $C=XY-YX$，$n$ 为环境空间维数。在代数闭域上，$\ker C^n$ 有公共完全不变旗标，$X,Y$ 在 $\operatorname{im} C^n$ 上都可逆，且 $q^{\dim\operatorname{im} C^n}=1$。Lean 中的 `Flag` 每次在商空间中添加一条公共特征直线。`SolvablePair` 表示存在一个包含两生成元的括号封闭子空间，其导出列有限步后为零。这等价于最小的这样的括号封闭子空间可解，因为取导出子空间保持包含关系。

若 $X,Y$ 可逆，$q$ 的阶为 $r\ge2$，记 $B=K[X,Y]$ 和 $R=K[X^r,Y^r]$。在有限维结合代数中，证明按两个指数模 $r$ 的余数分组。与 $X,Y$ 都交换的 $B$ 中元素恰构成 $R$。去掉余数对 $(0,0)$ 的分量后，剩余单项式张成 $[B,B]$，这也恰好是包含 $X,Y$ 的最小括号封闭子空间。因此

$$
\dim B=r^2\dim R,\qquad \dim [B,B]=(r^2-1)\dim R.
$$

在代数闭的零特征域上，定理 2 给出了更具体的描述。先在 $K[X^r]$ 和 $K[Y^r]$ 里分别取多项式根，把两个生成元归一化为 $r$ 次幂等于单位元的算子。取第一个归一化算子的特征值 $1$ 对应的空间 $E$，沿第二个算子的轨道得到 $r$ 个直和分量。Lean 用 $E^r$ 的坐标写张量标准形。存在可逆且彼此交换的 $U,W\in\operatorname{End}(E)$，使得在同一组坐标中

$$
(Xv)_i=q^i Uv_i,\qquad (Yv)_i=Wv_{i-1},\qquad i\in\mathbb Z/r\mathbb Z.
$$

在非零空间上，可逆解不可约当且仅当 $n=r$。固定 $q$，两组不可约可逆解同时相似当且仅当它们的 $X^r$ 和 $Y^r$ 分别相等。这两个幂在不可约时都是标量算子。一般情形下，`matrix_model` 给出从 $M_r(R)$ 到环境算子代数的单射，像恰为 $B$。它把迹在 $R$ 中为零的矩阵恰好映到 $[B,B]$。这就同时给出 $B\simeq M_r(R)$ 和生成李代数 $\mathfrak g\simeq\mathfrak{sl}_r(R)$。

### 定理 5 · 多参数交换关系

设 $p$ 是素数，$q$ 是复数域中的本原 $p$ 次单位根，$H$ 是 $\mathbb F_p$ 上的交错矩阵，即 $H^{\mathsf T}=-H$ 且对角线为零。其秩为偶数 $2s$。存在一族可逆 $n$ 阶复矩阵满足 $X_iX_j=q^{H_{ij}}X_jX_i$ 当且仅当 $p^s\mid n$。这里指数取模 $p$ 的代表元。证明每次分离一个非退化二维平面，交错型的秩减少二，表示维数相应除以 $p$。

特别地，$k$ 个两两反交换的可逆矩阵存在当且仅当 $2^{\lfloor k/2\rfloor}\mid n$。若 $n=2^\nu m$ 且 $m$ 为正奇数，最大个数为 $2\nu+1$。例如六阶时可以取三个，无法取四个。

## 下载与验证

安装 Git 和 [Elan](https://github.com/leanprover/elan)，然后克隆项目。

```sh
git clone https://github.com/whyyy256/quantum-powers.git
cd quantum-powers
lean --version
lake exe cache get
lake build
lake env lean Audit.lean
LEAN_NUM_THREADS=2 lake env leanchecker -v QuantumPowers
```

[lean-toolchain](lean-toolchain) 指定 Lean 4.37.0。[lakefile.toml](lakefile.toml) 和 [lake-manifest.json](lake-manifest.json) 固定 Mathlib 及其依赖。首次运行会下载工具链和依赖缓存。使用 VS Code 时，安装 Lean 4 扩展并打开仓库根目录。

[Audit.lean](Audit.lean) 遍历导入环境中 `QuantumPowers` 命名空间下的声明，检查传递公理依赖。仅允许 `propext`、`Classical.choice`、`Quot.sound`。文件末尾还用内核计算核对数表和命题 D 的边界例子。主定理的证明对任意满足假设的输入成立。最后一条命令让 Lean 内核在各模块的导入环境中重放编译好的声明。

## 定理 4 · 两个可逆矩阵的维数公式

在 Lean 中，`plane K x y` 是两个元素张成的子空间，`V ^ m` 采用 Mathlib 的子空间乘法，`pure V m` 是映射 $z\mapsto z^m$ 在 $V$ 上的像所张成的空间。记

$$
H_m=\dim V^m,\qquad P_m=\dim V^{(m)}.
$$

若 $XY=qYX$，$q$ 为本原 $r$ 次单位根，$r\ge 2$，且 $X,Y$ 都可逆，令 $T=Y^{-1}X$，$h=\deg\mu_{T^r}$。写 $m=ar+b$，$0\le b<r$，则

$$
H_m=\min(m+1,rh),\qquad P_m=(b+1)\min(a+1,h).
$$

可从 [矩阵定理](QuantumPowers/Matrices.lean) 中的 `matrix_theorem4` 读起。Lean 用 `Mˣ` 表示可逆矩阵，逆元取自单位群。`deg K t` 取最小多项式次数。`theorem4` 只要求比值 $T$ 在底域上整，不要求整个代数有限维。矩阵情形自动满足整性。

| 要核对的内容 | 文件与声明 |
| --- | --- |
| $aXY=bYX$ 且 $a,b$ 不同时为零时，交换子奇异或两者迹均为零 | [Matrices](QuantumPowers/Matrices.lean) 的 `original` |
| 单位根处的系数支持与跨周期公式 | [Coefficients](QuantumPowers/Coefficients.lean) 的 `adjacent`、`block`、`support_iff` |
| 有序化、Vandermonde 插值、纯幂的张成式 | [Spaces](QuantumPowers/Spaces.lean) 的 `word_span`、`interpolate`、`pure_span` |
| 最小多项式约化保持指数的余数，且可逆时 $\deg\mu_T=rh$ | [Reduction](QuantumPowers/Reduction.lean) 的 `by_residue`、`degree_unit` |
| 定理 4 及只需 $Y$ 可逆的公式 | [Ranks](QuantumPowers/Ranks.lean) 的 `theorem4`、`one_unit` |
| $r\mid n$ 及 $1\le h\le n/r$ | [Matrices](QuantumPowers/Matrices.lean) 的 `order_divides`、`height_bound` |
| 首次降维、首次分离和稳定段的算术结论 | [Sequences](QuantumPowers/Sequences.lean) 的 `firstDrop`、`firstGap`、`tail` |

固定 $n$ 和本原 $r$ 次单位根时，正整数 $h$ 可以实现当且仅当 $r\mid n$ 且 $rh\le n$。构造中取 $Y$ 为循环移位，使 $T=Y^{-1}X$ 成为对角矩阵，$T^r$ 恰有 $h$ 个不同的对角值。因此双生成元给定高度时的最小阶数是 $rh$。当 $m\ge rh-1$，有 $H_m=rh$ 和 $P_m=(m\bmod r+1)h$。

仅知道生成元各自的特征多项式还不够。[四阶例子](QuantumPowers/Boundary.lean) 中的 `same_charpoly` 与 `different_squares` 固定 $Y$，令 $X=\operatorname{diag}(J,-J)$，其中 $J$ 是对角线为 $1$、右上角为 $a$ 的二阶上三角矩阵。改变 $a$ 不改变特征多项式，但 $(P_2,H_2)$ 在 $a=0$ 时为 $(1,2)$，在 $a\ne0$ 时为 $(2,3)$。

## 命题 A 与参数的唯一性

设 $V$ 是有限维复结合代数中的二维子空间，$[V,V]$ 为交换子所张成的空间。若其中有一个非幂零元，则 $V^{(2)}=V^2$ 当且仅当 $V$ 有一组量子交换基且参数的阶大于二。原文的可逆交换子版本见 `matrix_corollary`。更一般的判据和两种读阶方法见 [Matrices](QuantumPowers/Matrices.lean) 的 `propositionA`、`recover_order`。

- [Pencil](QuantumPowers/Pencil.lean) 的 `separate` 用两组线性映射逐个消去权值不同的向量。它同时给出有序单项式的线性无关性，以及 $xy-yx=x^2$ 时 $x$ 幂零的结论。
- [Recognition](QuantumPowers/Recognition.lean) 的 `recognize` 对二次关系做换基。[Detection](QuantumPowers/Detection.lean) 的 `potter`、`detect` 允许生成元奇异。
- [Rigidity](QuantumPowers/Rigidity.lean) 的 `parameter_rigidity` 证明了更精确的结论。若 $[x,y]$ 不幂零且 $q$ 的阶大于二，另一组量子交换基只能保留两条生成直线，或把它们互换。相应参数分别为 $q$ 和 $q^{-1}$。这用到了 $y^2,yx,x^2$ 的线性无关性。仅知道维数序列时不具备这项信息。

设 $r>2$ 且 $YX$ 非幂零。在任一组基中，若非零矩阵 $B$ 给出齐次二次关系，则 $B$ 可逆，$-B^{-1}B^{\mathsf T}$ 的谱为 $\{q,q^{-1}\}$。五阶例子中，分别用 $q,q^2$ 可实现完全相同的两条维数序列，量子生成平面却不同。

若 $q$ 的阶为 $r$ 且 $YX$ 不幂零，[product_lower](QuantumPowers/Detection.lean) 给出 $H_m\ge\min(m+1,r)$，特别是 $H_r\ge r$。若将交换子不幂零放宽成非零，取 $X=\operatorname{diag}(2,1)$、$Y=E_{12}$，则 $V^{(2)}=V^2$，然而量子交换基的参数只能是 $2$ 或 $1/2$。

## 命题 B 与共同分块

[Singular](QuantumPowers/Singular.lean) 的 `propositionB` 从四个给定的公共块出发，在直积代数中计算。各块的生成元依次写成 $(yt,y)$、$(bn,b)$、$(x,xz)$、$(X,Y)$。其中 $y,t,b,x$ 可逆，$n,z,X,Y$ 幂零。前三块的参数分别为 $h=\deg\mu_{t^r}$、$u=\deg\mu_n$、$v=\deg\mu_z$，末块作用在 $w$ 维空间上。由 `nil_index`，$u,v$ 也是原来相应生成元的幂零指数。

对 $m\ge w$，令 $s=b_0+1$，这里 $b_0=m\bmod r$，并令 $L_s(d)=s\lfloor d/r\rfloor+\min(s,d\bmod r)$。则

$$
H_m=\min(m+1,rh+u+v),\qquad
P_m=\min\big(s(\lfloor m/r\rfloor+1),sh+L_s(u)+L_s(v)\big).
$$

[Ends](QuantumPowers/Ends.lean) 证明端点列的独立性、两端重叠的计数以及最小多项式次数相加。`double_nil` 从作用像构成的降链证明末块消失的界。[Fitting](QuantumPowers/Fitting.lean) 的 `singular_matrices` 直接接受任意满足交换关系的方阵对，给出上述参数的存在性与 $w\le n$。证明先按 $Y$ 的高次幂像与核分解，再在两块里按 $X$ 分解。`joinBlocks` 把块对角算子嵌回原空间，`transport` 证明两个秩都保持。若只知道 $Y$ 可逆，也可以直接用 `one_unit`，无需给出分块。

界 $w$ 不能统一提前。取 $w$ 阶幂零 Jordan 块和零矩阵，两个空间在 $w-1$ 次仍非零。即使固定 $w=3$，取 $X=E_{12}+aE_{23}$、$Y=E_{13}$，两种平方空间都等于 $\operatorname{span}\{aE_{13}\}$，维数随 $a$ 是否为零而变。

## 命题 C 与有限恢复

设有 $k\ge2$ 个可逆生成元，共用同一个阶为 $r\ge2$ 的交换参数。代码中的 `family q xs` 规定列表中靠后的元素乘靠前的元素等于反向乘积的 $q$ 倍，按原文下标逆序存放即可。部分定理将列表长度写作 `k+1`，因此其中的自然数变量比这里的生成元数小一。

记 $C=\operatorname{span}\{X_i^r\}$，$c_t=\dim C^t$。由 [Many](QuantumPowers/Many.lean) 的 `pure_many`，即使生成元奇异，仍有 $V^{(ar+b)}=C^aV^b$。[Bands](QuantumPowers/Bands.lean) 通过逐次共轭证明可逆时的直和分解。[Hilbert](QuantumPowers/Hilbert.lean) 的 `propositionC` 给出

$$
P_{ar+b}=\binom{b+k-1}{k-1}c_a,\qquad
H_m=[z^m]\,(1+z+\cdots+z^{r-1})^k\sum_{t\ge0}c_t z^{rt}.
$$

`convolution` 是右侧逐次乘上 $1+\cdots+z^{r-1}$ 的系数递推。

两条序列首次分离的次数恰为 $r$。取 $k=2$，有 $c_t=\min(t+1,h)$，故纯幂公式化为 $(b+1)\min(a+1,h)$。此时乘积空间的生成函数化为 $(1-z^{rh})/(1-z)^2$，其第 $m$ 项为 $\min(m+1,rh)$，正是定理 4。

只读纯幂维数就能恢复全部结果，步骤如下。

1. 取 $k=P_1$，从 $m=2$ 起找到第一个 $P_m\le P_1$ 的位置，这就是 $r$。
2. 读取 $c_t=P_{rt}$，直到首次 $c_n=c_{n+1}$。此后 $c_t=c_{\min(t,n)}$。
3. 将这段有限数据代入上面的两条公式。若环境代数为 $A$，存在 $n<\dim A$ 满足停止条件。

第一步由 [Recover](QuantumPowers/Recover.lean) 的 `recover_many` 证明。`reconstruction` 允许比较不同环境代数。[Stopping](QuantumPowers/Stopping.lean) 的 `finite_recovery` 证明后两步。关键是取 $C$ 中的可逆元 $z$，由 $zC^n\subseteq C^{n+1}$ 及等维得到相等。等式再右乘 $C$ 即逐次传递。

若 $c_t$ 从 $N$ 起恒为 $d>0$，则当 $m\ge rN+k(r-1)$ 时，$H_m=r^{k-1}d$。$P_m$ 的全部最终周期恰为 $r$ 的倍数。给定两条候选序列，只需令 $c_t=P_{rt}$，再同时核对两条公式及下面的数值判据，就得到了允许矩阵阶数变化时的充要条件。

## 命题 D 与 Macaulay 数值判据

[PropositionD](QuantumPowers/PropositionD.lean) 中的 `propositionD` 直接使用矩阵表述。固定特征零域 $K$、正整数 $k,r$ 以及 $K$ 中的本原 $r$ 次单位根 $q$。令 $c\colon\mathbb N\to\mathbb N$，定义

$$
d_0=c_0,\qquad d_i=c_i-c_{i-1}\quad(i\ge1).
$$

存在某个 $n\ge1$ 及 $k$ 个可逆矩阵 $X_1,\ldots,X_k\in M_n(K)$，使得当 $i<j$ 时 $X_iX_j=qX_jX_i$，且对每个 $t\ge0$ 都有 $c_t=\dim_K(\operatorname{span}_K\{X_1^r,\ldots,X_k^r\})^t$，当且仅当下列条件同时成立。

1. $c$ 单调不减且 $c_0=1$。
2. $d_1\le k-1$，且 $d_i$ 最终恒为零。
3. 对每个 $i\ge1$，$d_{i+1}\le d_i^{\langle i\rangle}$。

在 [Macaulay](QuantumPowers/Macaulay.lean) 中，`grow i m` 按贪心二项展开计算 $m^{\langle i\rangle}$。从下标 $i$ 开始，每步取不超过余数的最大二项式 $\binom{a_j}{j}$，减去这一项后将下标减一，余数为零即可停止。展开后将每一项的上下标同时加一再求和。零的提升为零。例如

$$
13=\binom53+\binom32,\qquad
13^{\langle3\rangle}=\binom64+\binom43=19.
$$

### 有限输入

`Macaulay.table xs last` 先逐项读取列表 $xs$，然后永远返回 $last$。[Criterion](QuantumPowers/Criterion.lean) 证明有限检查等价于完整的数值条件。`propositionD_table` 进一步证明它等价于存在满足要求的矩阵。这里的 $k$ 是矩阵总数，传给 `check` 的是归一化后剩下的变量数 $k-1$。

```lean
import QuantumPowers
open QuantumPowers.Macaulay

#eval check 4 (table [1,5,13,26] 45) 4  -- true
#eval check 4 (table [1,5,13,26] 46) 4  -- false
```

这两组输入都对应五个生成元。前四个差分为 $1,4,8,13$，下一个差分最大为 $19$，所以稳定值恰好能取到 $26+19=45$。[Audit.lean](Audit.lean) 还把这两次计算分别转为矩阵存在性和不存在性的证明。

### 从矩阵到交换代数

[Classification](QuantumPowers/Classification.lean) 的 `classification` 给出双向判据。固定特征零域、参数 $q$ 和生成元数 $k\ge1$。允许有限维非零结合代数变化，能实现的中心序列恰好为

$$
c_t=\dim\big(\operatorname{span}\{1,b_1,\ldots,b_{k-1}\}\big)^t,
$$

其中 $b_i$ 取自某个有限维非零交换代数 $B$。式中包含 $1$，所以这正是次数至多 $t$ 的单项式张成空间的维数。

必要性通过中心元生成的交换子代数及一个可逆元归一化得到。充分性先给每个 $b_i$ 加上适当的标量，使它可逆且保持张成空间。[Lift](QuantumPowers/Lift.lean) 的 `realize` 在从 $(\mathbb Z/r)^k$ 到 $B$ 的函数空间上构造带权循环移位。每一坐标绕回起点时乘指定单位元，并用后续坐标给出的相位保证交换关系。由 `full_turn`，绕一圈恰好得到指定的乘法算子，整个构造无需在 $B$ 中开根。表示空间维数是 $r^k\dim B$，没有断言这是最小值。

[PropositionD](QuantumPowers/PropositionD.lean) 中的 `matrix_realized_iff` 使用忠实的左正则表示把有限维结合代数嵌入矩阵代数，并证明所有中心幂空间的维数在嵌入下保持不变。

### 从交换代数到数值判据

必要性与充分性均在 Lean 中直接证明。关键在于用一族对取因子封闭的单项式同时记录所有过滤层的基。

1. [Colex](QuantumPowers/Colex.lean) 将同次数单项式按余字典序从零编号。[Staircase](QuantumPowers/Staircase.lean) 先按次数、再按编号选取尚未落入前面各项张成空间的单项式。一个单项式能由更早的项表示时，乘上同一个变量后仍然如此。因此选出的单项式对取因子封闭，其中次数恰为 $i$ 的有 $d_i$ 个。
2. [Compress](QuantumPowers/Compress.lean) 对两个变量做压缩，同时保持各层大小和取因子封闭性。[Shadow](QuantumPowers/Shadow.lean) 将压缩后的单项式按是否含最小变量拆开，归纳证明 `shadow_bound`，得到每一层的 Macaulay 增长上界。
3. [RealizeO](QuantumPowers/RealizeO.lean) 在每一层取编号最小的 $d_i$ 个单项式。增长不等式保证所得集合 $F$ 对取因子封闭，一次项上界保证至多需要 $k-1$ 个变量。在 $F$ 上的函数空间中定义平移算子，越出 $F$ 时取零。验证这些算子的乘法和线性无关性后，就得到所需的有限维交换代数。

上述证明允许矩阵阶数变化。给定序列所需的最小矩阵阶数仍是一个独立问题。
