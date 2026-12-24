# 第三十七章　循环覆盖填回分支圆，为什么二重情形留下对称矩阵

无限循环覆盖留下变量 $t$，它记下沿切开的曲面跨了一层。但真正的闭三维流形常常来自有限次循环覆盖：跨过若干层之后回到起点，再把原结附近除去的实心环面填回去。这两个操作并不是一回事。先取有限覆盖会留下一个沿分支结绕行的自由生成元，最后的分支填充才将其杀掉。在二重情形，剩余矩阵可用整数行列变换化为 Seifert 矩阵与转置之和。

## 37.1 先合并无限多层，再填回分支圆

沿用[Seifert 曲面切开的 Alexander 模](36_seifert_surface_cutting_and_alexander_matrix.md)。记 $A_K=H_1(\widetilde X;\mathbb Z)$。对 $n\ge2$，令 $X_n$ 为 $\widetilde X$ 按 $t^n$ 取商的 $n$ 重无分支外部覆盖。为原结外部取有限 CW 分解，提升后的胞腔链群都是自由 $\Lambda$ 模，并有短正合链复形列
$$
0\longrightarrow C_*(\widetilde X)
\xrightarrow{t^n-1}C_*(\widetilde X)
\longrightarrow C_*(X_n)\longrightarrow0.
$$
左箭头在自由模上单射，右边正是让每个胞腔的层指标按模 $n$ 识别。取同调长正合列，由 $H_0(\widetilde X)=\mathbb Z$ 且 deck 作用在其上为恒等，得到
$$
0\longrightarrow A_K/(t^n-1)A_K
\longrightarrow H_1(X_n;\mathbb Z)\longrightarrow \mathbb Z\longrightarrow0 .
\tag{37.1}
$$
这里有一个可具体选出的分裂生成元。绕原结子午线走 $n$ 次的提升在 $X_n$ 边界闭合，而继续提升到 $\widetilde X$ 则首尾相差 $t^n$（方向选择相反时取负）。连接同态将该闭路送到一个生成元：在链级别，一个提升路径的边界是 $(t^n-1)$ 乘起点，故所得零维类是带单位系数的点。将这条覆盖子午线记为 $\mu_n$，便有 $H_1(X_n)\cong A_K/(t^n-1)A_K\oplus\mathbb Z[\mu_n]$。

外部覆盖的边界仍为单个环面，因为原边界环面的子午线本身已经映满循环 deck 群。分支填充时用局部模型 $(\theta,z)\mapsto(\theta,z^n)$ 粘一个实心环面，把覆盖边界的 $\mu_n$ 作为被填掉的子午线；经 Mayer–Vietoris，这恰删除 $[\mu_n]$，因为实心环面的另一生成元由边界经度已经识别，没有额外的一阶同调。记所得闭三维流形为 $\Sigma_n(K)$，便得
$$
H_1(\Sigma_n(K);\mathbb Z)\cong A_K/(t^n-1)A_K.
\tag{37.2}
$$
这个式子既包含循环识别的关系，也包含分支填充的关系，若只取有限外部覆盖便会多留一份整数方向。

## 37.2 二重分支覆盖的整数消元

取 $n=2$，在 $\Lambda/(t^2-1)$ 中选整数基 $1,t$，仍沿用 $tV-V^{\mathsf T}$ 的呈示。在这组基中，乘以 $t$ 是交换两份坐标的整数算子，所以 (37.2) 的整数呈示矩阵是
$$
B=\begin{pmatrix}-V^{\mathsf T}&V\\V&-V^{\mathsf T}\end{pmatrix}.
$$
不能简单把变量代为 $-1$，或用除以二的特征坐标变换在整数格上对角化，因为这种坐标变换一般不是整数可逆矩阵。但这里恰有更好的整数消元。先将第一块行加到第二块行，使第二行两块都等于 $D=V-V^{\mathsf T}$；再由第二块列减去第一块列，得到
$$
\begin{pmatrix}
-V^{\mathsf T}&V+V^{\mathsf T}\\
D&0
\end{pmatrix}.
$$
交换两块行，第一块行变为 $(D,0)$。由 (36.1)，$D$ 在整数上可逆，故仍用整数行变换把左下块消掉，并将 $D$ 化为单位块。结果给出精确的整数群同构
$$
H_1(\Sigma_2(K);\mathbb Z)
\cong \operatorname{coker}_{\mathbb Z}(V+V^{\mathsf T}).
\tag{37.3}
$$
这张对称矩阵的行列式在模二下与 $D$ 相同，所以非零且为奇数。于是双覆盖的一阶同调是有限群，其阶恰为 $|\Delta(-1)|$；若要知道各循环因子而非只知道阶数，仍须用对称矩阵的 Smith 标准形。

## 37.3 更多覆盖层可由单位根读出秩和有限群的阶

对任意 $n\ge2$，在整数模 $\Lambda/(t^n-1)$ 的基 $1,t,\ldots,t^{n-1}$ 下，(36.2) 与 (37.2) 给一张 $2gn$ 阶整数呈示矩阵。扩到复数域后，因为 $t^n-1$ 的根全部单且互异，便可按 $n$ 次单位根分成直和：每一份矩阵为 $\zeta V-V^{\mathsf T}$。因而
$$
\operatorname{rank}_{\mathbb Z}H_1(\Sigma_n(K);\mathbb Z)
=\sum_{\zeta^n=1}\dim_{\mathbb C}\ker(\zeta V-V^{\mathsf T}).
\tag{37.4}
$$
对于方阵，核与余核的复维数相等；右式由呈示矩阵扩标量后求余核得到。当所有单位根上的 $\Delta(\zeta)$ 均非零时，整数呈示矩阵行列式非零，其绝对值就是有限群阶。复对角分解给出
$$
|H_1(\Sigma_n(K);\mathbb Z)|=
\left|\prod_{\zeta^n=1}\Delta(\zeta)\right|.
\tag{37.5}
$$
乘一个允许的单位 $\pm t^j$ 只会使积多一个模长为一的因子，故不影响阶数。若某个单位根使多项式为零，(37.5) 的有限群结论就不能使用：此时有自由部分，而仍可能同时有挠部分。这里复数分解便于读出秩与行列式，但不能直接读出整数群的各循环因子，这正是上一节不用除以二的消元格外重要的原因。

## 习题

<div data-mb-exercise="ch37-ex01">

**练习 37.1。** 对练习 36.3 给出的 Seifert 矩阵，算双分支覆盖的一阶整数同调（不仅求阶，还求循环因子）。

</div>

<div data-mb-exercise="ch37-ex02">

**练习 37.2。** 若 $V=\begin{pmatrix}1&0\\1&-1\end{pmatrix}$，先算 $\Delta(t)$ 和 $\Delta(-1)$，再从对称矩阵的整数余核确定双分支覆盖的一阶同调。

</div>

<div data-mb-exercise="ch37-ex03">

**练习 37.3。** 对练习 36.3 的矩阵，用复单位根分别判断三重和六重分支覆盖的一阶同调。三重时求有限群阶；六重时求自由秩，说明为什么不能再用乘积作为有限群阶。

</div>

<div data-mb-exercise="ch37-ex04">

**练习 37.4。** 给定矩阵 $V=\begin{pmatrix}3&1\\2&3\end{pmatrix}$。算它的对称矩阵行列式和两个 Smith 因子，判断双分支覆盖的一阶同调是否为循环群。为什么只知道 Alexander 多项式一个点上的值不能完成这一步？

</div>

<div data-mb-exercise="ch37-ex05">

**练习 37.5。** 若某结的 Alexander 多项式代表是 $\pm t^j$，证明所有有限循环分支覆盖的一阶整数同调都为零。这个同调计算是否已经给出了三维球面判据？还缺哪一项信息？

</div>

[查看本章题解](SOLUTIONS.md#第三十七章)
