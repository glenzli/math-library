# 第二百七十一章　行列式下界与格覆盖：为何一个大子行列式会阻止所有分数舍入都具有很小误差？

寻找差异小的着色通常需要算法或概率构造；相反，要证明某个范围系统难以平衡，需要一个能排除任意着色策略的下界证书。上一章已经证明遗传差异能够控制任意分数向量的零一舍入误差。若某方阵描述的线性映射把单位立方体的体积大幅放大，那么整数舍入意味着用局部误差立方体覆盖一个格的基本区域。覆盖必须消耗足够体积，这便把继承所有列子集着色的差异下界转换为一个完全不同的量，即某个子方阵的行列式大小。

## 271.1 从分数舍入得到整个欧氏空间的格覆盖

设 $A$ 是 $m\times n$ 的实矩阵。沿用[第 270 章](270_iterated_partial_coloring_and_hereditary_rounding.md)对矩阵差异、遗传差异与零一线性差异的定义，特别已证
$$
 \operatorname{lindisc}_{[0,1]}(A)\le\operatorname{herdisc}(A).
$$
若 $B$ 是从 $A$ 中选取某 $k$ 行、$k$ 列形成的方阵，则 $\operatorname{herdisc}(B)\le\operatorname{herdisc}(A)$。因为对任意 $B$ 的列子集，从 $A$ 取相同的列子集和一个对应的最小差异符号，删除未选行不会增大最大绝对行和；再对列子集取最大值即得这一关系。

假设 $B$ 可逆，记 $H=\operatorname{herdisc}(A)$，并在 $\mathbb R^k$ 中取满秩格
$$
 \Lambda=B\mathbb Z^k=\{Bz:z\in\mathbb Z^k\}.
$$
由遗传差异的舍入结论，对任意 $u\in[0,1)^k$，存在 $w\in\{0,1\}^k$ 使 $\|B(u-w)\|_\infty\le H$。任意 $x\in\mathbb R^k$ 均可将 $B^{-1}x$ 逐坐标分解成整数部分 $z$ 与分数部分 $u$，故
$$
 x=Bz+Bu,qquad \|x-B(z+w)\|_\infty\le H.
$$
也就是说，每个欧氏空间中的点均距某个格点至多 $H$（以最大范数度量）。令 $Q_H=[-H,H]^k$，便得到覆盖关系
$$
 \mathbb R^k=\bigcup_{\lambda\in\Lambda}(\lambda+Q_H).
 \tag{271.1}
$$
虽然舍入定理只直接作用于单位立方体中的向量，但格的平移结构使它控制所有空间中的点。

## 271.2 一个基本平行体必须有足够的覆盖体积

设 $B$ 是可逆实方阵，取半开平行体 $P=B[0,1)^k$。整数格的半开基本域 $[0,1)^k$ 在各整数平移下完全划分 $\mathbb R^k$；经线性双射 $B$ 映射，其对应平移族 $\{P+\lambda:\lambda\in\Lambda\}$ 也完全划分 $\mathbb R^k$，而 $\operatorname{vol}P=|\det B|$。

**引理（格覆盖的体积下界）。** 若 $Q\subseteq\mathbb R^k$ 是有界可测集，且其所有格平移覆盖 $\mathbb R^k$，则 $\operatorname{vol}Q\ge|\det B|$。

**证明。** 对每个 $x\in P$，由覆盖性质有 $\sum_{\lambda\in\Lambda}\mathbf1_Q(x-\lambda)\ge1$。积分后，
$$
 \begin{aligned}
 |\det B|&=\int_P 1\,dx
 \le\sum_{\lambda\in\Lambda}\int_P\mathbf1_Q(x-\lambda)\,dx\\
 &=\sum_{\lambda\in\Lambda}\int_{P-\lambda}\mathbf1_Q(y)\,dy
 =\int_{\mathbb R^k}\mathbf1_Q(y)\,dy=\operatorname{vol}Q .
 \end{aligned}
$$
交换求和和积分可用非负函数的单调收敛；实际上 $P,Q$ 均有界，只有有限多个格点的平移与这次积分有关（$B^{-1}$ 将有界集变成有界集，后者包含的整数点有限）。最后一个等式使用所有基本域整数格平移恰划分空间，允许覆盖立方体彼此重叠。证毕。

这个证明没有从每个基本域只选取其中一个平移，而是计算整个覆盖的总重数至少为一，所以不需要覆盖是无重的铺分。

## 271.3 遗传差异的行列式下界

对实矩阵 $A$ 定义行列式下界参数
$$
 \operatorname{detlb}(A)=
 \max_{1\le k\le\min(m,n)}
 \ \max_{B\text{ 为 }A\text{ 的 }k\times k\text{ 子方阵}}
 |\det B|^{1/k}.
$$
若所有子方阵都为零，则该参数取零。奇异的子方阵也可留在最大值计算中，它们对应零值。

**定理（遗传差异的行列式下界）。**
$$
 \operatorname{herdisc}(A)\ge\frac12\operatorname{detlb}(A).
 \tag{271.2}
$$

**证明。** 对任意非奇异 $k\times k$ 子方阵 $B$，以 $H=\operatorname{herdisc}(A)$ 代入式 (271.1)，得到 $Q_H$ 的格平移覆盖。格覆盖引理给
$$
 (2H)^k=\operatorname{vol}Q_H\ge|\det B|.
$$
取正的 $k$ 次方根、移项得 $H\ge|\det B|^{1/k}/2$。奇异子方阵的行列式值为零，对其不等式自动成立。再取所有子方阵的最大值得结论。证毕。

注意这里的结论是遗传差异下界，而非普通差异的普遍下界。普通差异只要求为全体列同时找到一组正负号；但若某个列子集必须产生大误差，不能直接说全体列着色也必然有该误差，因为其他列可能恰好抵消它。

## 271.4 两种简单的例子

假设 $B$ 是一个 $k$ 阶实矩阵，满足 $BB^{\mathsf T}=kI$（例如某些正负一矩阵），则
$$
 |\det B|^2=\det(BB^{\mathsf T})=k^k .
$$
于是 $\operatorname{herdisc}(B)\ge\sqrt k/2$。若这样的方阵是一个更大的矩阵的子方阵，同样得到该矩阵遗传差异的这个下界。

而对单位矩阵 $I_k$，所有非空列子矩阵的普通差异均为一：每个选中的列在对应行形成一个唯一的正负符号。因此遗传差异为一。其行列式下界参数为一，式 (271.2) 仅给下界 $1/2$。这也符合舍入几何：任意实数可以舍入至距离不超过 $1/2$ 的整数，$[-1/2,1/2]^k$ 的整数格平移恰好覆盖空间。我们利用遗传差异来上界所需覆盖半径，可能有常数损失，因此本定理不能保证对任意矩阵都给出精确的遗传差异值。

## 习题

<div data-mb-exercise="ch271-ex01">

证明任意可逆矩阵 $B$ 的半开平行体 $B[0,1)^k$ 在格 $B\mathbb Z^k$ 的平移下恰好划分 $\mathbb R^k$。为什么这里选用半开而非闭的单位立方体？

</div>

<div data-mb-exercise="ch271-ex02">

设 $B=\operatorname{diag}(2,3)$。求基本平行体的面积与格覆盖引理对 $[-H,H]^2$ 的必要半径下界。再直接判断实际使用最大范数时，覆盖整个空间所需的最小半径。

</div>

<div data-mb-exercise="ch271-ex03">

考虑方阵 $B=\left(\begin{smallmatrix}1&1\\1&-1\end{smallmatrix}\right)$。计算其行列式下界参数，并直接枚举两个符号坐标，求普通差异与遗传差异。比较式 (271.2) 给出的下界。

</div>

<div data-mb-exercise="ch271-ex04">

若实矩阵 $A$ 的某个 $k$ 阶子方阵满足 $BB^{\mathsf T}=cI$，其中 $c>0$，求行列式下界给的 $\operatorname{herdisc}(A)$ 估计。为什么不必知道其他行列的内容？

</div>

<div data-mb-exercise="ch271-ex05">

构造一个矩阵，其普通差异为零，但遗传差异不为零。说明这并不违反行列式下界定理。

</div>
