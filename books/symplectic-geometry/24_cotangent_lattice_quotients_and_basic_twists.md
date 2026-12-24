# 第二十四章　为每条环面找到原点，什么时候还能把它们摆成 Lagrange 截面

上一章的剪切例子有全局截面，却不能统一排好整数周期基。反过来，也可以让整数周期基和作用函数都毫无绕行问题，而一整片底空间的辛面积仍无法用移动纤维原点消掉。要把这项障碍单独拿出来，先把每条纤维理解成底空间协向量对周期格取商，再比较以不同截面作原点时标准辛形式少了什么。

## 24.1 底空间的协向量格可以直接做成环面

设 $B$ 是 $n$ 维光滑流形，$\Lambda\subset T^*B$ 是一个周期格丛：任一点附近，$\Lambda_b$ 都由一组光滑闭一形式 $\alpha_1,\ldots,\alpha_n$ 的点值作整系数组合给出，且这些点值张成 $T_b^*B$。局部缩小后写 $\alpha_i=dI_i$，$I_i$ 构成坐标。记纤维商为
$$
J=T^*B/\Lambda,\qquad \pi_J:J\to B.
$$
用 $p=\sum_i p_i\,dI_i$ 作协向量坐标，商让每个 $p_i$ 按周期一取值，所以局部是 $B$ 的开集与 $\mathbb T^n$ 的乘积。换基时坐标通过光滑的整格等价变换相接，故这些局部图定义了光滑的环面群丛。每条纤维拥有来自零协向量的原点。

在余切丛上取典范一形式 $\lambda_{(b,p)}(V)=p(d\pi_{(b,p)}V)$。本书使用 $\omega_{\rm can}=d\lambda$，局部为 $\sum_i dp_i\wedge dI_i$。若按光滑一形式 $\alpha$ 平移协向量，$\lambda$ 增加 $\pi^*\alpha$，故 $d\lambda$ 增加 $\pi^*d\alpha$。周期格的每个局部段都闭，沿它平移保持 $d\lambda$，所以原式在 $J$ 上下降为辛形式 $\omega_J$，纤维是 Lagrange 环面。$\lambda$ 本身一般不下降；格平移改变的正是一份非零底一形式。

## 24.2 有一个光滑截面，剩下一份底二形式

令 $\pi:(M,\omega)\to B$ 是局部具有[第二十二章](22_liouville_arnold_action_angle_from_period_lattices.md)作用角图的正则 Lagrange 环面纤维化，沿用 $\iota_{X_f}\omega=df$，周期格为 $\Lambda$。在每条纤维上，$J_b$ 作用于 $M_b$：若 $\eta\in T_b^*B$，把它延成局部一形式 $\widetilde\eta$，令竖直场满足 $\iota_Z\omega=\pi^*\widetilde\eta$。在作用角图，$Z$ 在 $M_b$ 上是常系数角速度 $\eta$，时间一作用只依赖于 $\eta$ 的模格类，且不依赖延拓。每纤维的作用自由且传递。局部作用的定义用的是同一个辛配对关系，故在重叠图上给出同一个作用。

**定理 24.1（截面归一化）。** 若 $\pi$ 有光滑截面 $\sigma$，则
$$
\Phi_\sigma:J\longrightarrow M,\qquad
[b,\eta]\longmapsto [\eta]\cdot\sigma(b)
$$
是覆底的微分同胚，并满足
$$
\Phi_\sigma^*\omega=\omega_J+\pi_J^*\beta,\qquad \beta=\sigma^*\omega,\quad d\beta=0 .
\tag{24.1}
$$
反过来，对任意闭二形式 $\beta$，右边的形式在 $J$ 上为辛形式，并且具有同一个 Lagrange 环面纤维化及周期格。

**证明。** 在作用角图写截面为 $\theta=\gamma(I)$，其中 $\gamma$ 取值于 $\mathbb T^n$，局部选实提升。$\Phi_\sigma$ 在这里就是 $\theta=p+\gamma(I)$，有光滑逆 $p=\theta-\gamma(I)$，并且
$$
\Phi_\sigma^*\omega=\sum_i dp_i\wedge dI_i+\sum_i d\gamma_i\wedge dI_i .
$$
最后一项在局部就是 $\sigma^*\omega$，所以拼成（24.1），闭性由拉回与微分可交换得到。反过来，$\omega_J+\pi_J^*\beta$ 闭。在局部若一个向量与所有向量的辛配对为零，先与竖直向量配对得其底分量为零，再与底方向配对得其竖直分量也为零，故非退化。它限制在纤维上为零，并且 $\iota_{\partial_{p_i}}\omega=dI_i$，所以全部周期格保持不变。

若换用另一截面，就是把 $\sigma$ 沿某个全局 $J$ 截面平移。这个截面在局部有协向量提升 $\eta_i$，交叠处相差闭的周期格段，所以 $d\eta_i$ 拼成一个全局闭二形式。由（24.1），新截面上的拉回是 $\beta+d\eta_i$。如果提升不能全局取为一个真实一形式，就不能把这项直接判为全局正合。

## 24.3 两个底空间上，两种不同的结论

**命题 24.2（全局实作用下的检验）。** 假定 $B$ 有全局作用函数 $I_1,\ldots,I_n$，其微分为每点的一组周期格基（不要求 $I:B\to\mathbb R^n$ 单射）。再假定有一个光滑截面。此时存在 Lagrange 截面，当且仅当 $\beta=\sigma^*\omega$ 全局正合。

**证明。** 依赖这组基，每个相对截面都有全局圆值分量 $\gamma_j:B\to\mathbb R/\mathbb Z$。它的局部提升的微分 $d\gamma_j$ 拼成全局闭一形式。两截面对辛形式拉回之差为
$$
\sum_j d\gamma_j\wedge dI_j=d\left(-\sum_j I_j\,d\gamma_j\right).
$$
因此若某截面 Lagrange，原来的 $\beta$ 必正合。若 $\beta=-d\eta$，沿全局一形式 $\eta$ 的模格类移动原点，所得截面的拉回为零。截面维数等于 $n$ 且嵌入，故它是 Lagrange 的。

**例 24.3（连乘积丛也可能没有 Lagrange 截面）。** 取 $B=\mathbb R^3\setminus\{0\}$，周期格由 $dx,dy,dz$ 生成。令 $r=\sqrt{x^2+y^2+z^2}$，设
$$
\beta=\frac{x\,dy\wedge dz+y\,dz\wedge dx+z\,dx\wedge dy}{r^3}.
$$
它是径向单位化映射到 $S^2$ 后拉回的球面面积形式：点乘法向的面积三重积在归一化后正好带 $r^{-3}$。因此 $\beta$ 闭，限制到单位球上给有向面积 $4\pi$。若它正合，则该积分由闭曲面上的 Stokes 等于零，矛盾。给乘积环面丛配 $\omega_J+\pi_J^*\beta$，周期基和光滑零截面都全局存在，却没有 Lagrange 截面。

换成底环面 $B=\mathbb T^2$，周期格由圆一形式 $dq_1,dq_2$ 生成，并取 $\beta=c\,dq_1\wedge dq_2$。此时零截面在 $c\ne0$ 不 Lagrange，但若 $c\in\mathbb Z$，$\gamma_1=cq_2,\gamma_2=0$ 是圆值截面，产生 $d\gamma_1\wedge dq_1=-c\,dq_1\wedge dq_2$，可以完全消掉 $\beta$。反之，任意圆值函数 $\gamma_i$ 在覆盖 $\mathbb R^2$ 上有实提升；沿整数平移的增量是不随点变的整数，因而
$$
d\gamma_i=a_{i1}\,dq_1+a_{i2}\,dq_2+dh_i,\qquad a_{ij}\in\mathbb Z
$$
其中 $h_i$ 为环面上的实函数。于是新截面拉回的积分为 $c+a_{21}-a_{12}$，正合项因 Stokes 消失。如果它为零，$c$ 必是整数。这里非零整数 $c$ 的底二形式不正合，但可由没有全局实提升的角平移消去；命题 24.2 要求实作用函数，正是为了排除这种变化。

## 习题

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 在 $B=\mathbb R^2$、$\Lambda=\mathbb Z\,dI_1+\mathbb Z\,dI_2$ 上取 $\alpha=I_1dI_2$。计算其模格平移如何改变 $\omega_J$。用它为扭曲形式 $\omega_J+c\,dI_1\wedge dI_2$ 找一个 Lagrange 截面。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 对例 24.3 的 $B$，记半径 $R>0$ 的外向球面为 $S_R^2$，直接计算 $\int_{S_R^2}\beta$。若将 $\beta$ 乘常数 $k$ 后作扭曲，哪些 $k$ 可以存在 Lagrange 截面？

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 在底环面 $\mathbb T^2$ 上取 $\gamma_1=2q_2,\ \gamma_2=3q_1$（圆值）。求它在扭曲形式 $\omega_J+c\,dq_1\wedge dq_2$ 下拉回的二形式。它何时 Lagrange？何时能将两个角函数提升为全局实值函数？

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 对标准乘积丛 $J$ 上形式 $\omega_J+\pi_J^*\beta$，证明任意从底拉回的函数的哈密顿场不依赖 $\beta$。若 $dH=\sum_i c_i\,dI_i$ 在一条纤维处给 $c_1=1/2,c_2=1/3$，其余为零，求这条纤维上轨道的最小正周期。

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 对底环面 $\mathbb T^2$ 和一个光滑周期函数 $f(q_1,q_2)$，写 $c=\int_{\mathbb T^2} f\,dq_1dq_2$。不调用环面的上同调计算，构造一个全局一形式 $\eta$ 使 $d\eta=(f-c)\,dq_1\wedge dq_2$。据此判断扭曲 $\beta=f\,dq_1\wedge dq_2$ 何时存在 Lagrange 截面。

</div>

[查看本章习题解答](SOLUTIONS.md#第二十四章)
