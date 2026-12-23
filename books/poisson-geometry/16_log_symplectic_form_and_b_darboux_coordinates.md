# 第十六章　Poisson 张量在一层上失去一对方向，怎样写成标准形

圆柱上的括号 $\{x,\theta\}=x$ 沿着 $x=0$ 消失，可它在两侧的逆形式都是 $dx/x\wedge d\theta$。这不是普通的光滑形式，却只在法向多出一个分母。要在更高维理解同样的退化，最好别急着把整张奇异层都看成零秩；一对方向失去配对时，剩下的方向仍有一份真正的辛几何。本章把法向分母吸收到基底里，证明一个横截零点足以给出这样的模型，再用一个可写出的原始一形式把横向变化消去。

## 16.1　先换掉法向的基底

设 $M$ 是无边界的 $2n$ 维光滑流形，$Z\subset M$ 是光滑嵌入超曲面。局部用 $(x,y_1,\ldots,y_{2n-1})$ 作坐标，使 $Z=\{x=0\}$。切于 $Z$ 的普通向量场的 $x$ 分量在 $x=0$ 消失，故能唯一写成 $x$ 乘光滑函数，例如用 Taylor 的积分余项得到除法。于是全体这类场在局部有一组自由生成元
$$
x\partial_x,\quad\partial_{y_1},\ldots,\partial_{y_{2n-1}}.
$$
同一模块在其他坐标下也有这种基底，彼此变换由光滑可逆的矩阵给出，所以它们定义秩 $2n$ 的向量丛 $T_bM$，称为 $b$ 切丛。在 $x=0$，第一个抽象基向量依然非零，只是它的普通向量场取值为零。对偶的第一基向量记为 $dx/x$；它在 $x\ne0$ 时就是普通一形式。

一个 $b$ 二形式在上述坐标中可唯一写成
$$
\omega=\frac{dx}{x}\wedge\alpha(x)+\beta(x),
\tag{16.1}
$$
其中 $\alpha(x),\beta(x)$ 是水平切片上的一形式和二形式，系数光滑地依赖 $x$。普通外微分在 $Z$ 外按同一基底计算，结果仍是光滑的 $b$ 形式，唯一延到 $Z$；记为 $d_b$。具体地写 $d_Z$ 为在固定 $x$ 的水平变量中求外微分，
$$
d_b\omega=d_Z\beta+\frac{dx}{x}\wedge
\bigl(x\partial_x\beta-d_Z\alpha\bigr).
\tag{16.2}
$$
闭且在 $b$ 切丛上逐点非退化的 $\omega$ 称为 **$b$ 辛形式**。若它换算成普通形式，通常有极点；非退化说的是它在新基底里的矩阵。

**定理 16.1（一次退化与 $b$ 辛对偶）。** 设 $\pi$ 是 $M$ 上的光滑 Poisson 双向量。若顶外幂 $\pi^{\wedge n}$ 与零截面相交横截，令 $Z$ 为其零集，则 $\pi$ 唯一提升成 $T_bM$ 上的非退化双向量，其逆是 $b$ 辛形式。反过来，$b$ 辛形式的逆通过自然映射 $T_bM\to TM$ 给光滑 Poisson 双向量，其顶外幂恰在 $Z$ 上横截为零。

**证明。** 先设给定 $\pi$。局部用普通顶多向量 $W$ 写 $\pi^{\wedge n}=x g W$，其中 $g$ 在 $Z$ 附近非零。由 Jacobi，任意 Hamilton 场 $X_f$ 保持 $\pi$，故也保持顶外幂。把 $\mathcal L_{X_f}(x g W)=0$ 限制到 $Z$，只剩 $g X_f(x)W=0$。所以每个 $X_f$ 在 $Z$ 切向，即 $\pi(dx,df)=0$ 于 $Z$。任意余切向量可作某个光滑函数在该处的微分，因此 $\pi$ 中每个 $\partial_x\wedge\partial_{y_j}$ 系数都可除以 $x$，写成光滑倍数的 $x\partial_x\wedge\partial_{y_j}$。提升的唯一性来自它在稠密开集 $M\setminus Z$ 上已定。提升后顶幂相对 $b$ 基底的系数为 $g$，故非退化。按本书约定，若 $V=\pi^\sharp\lambda$，其逆二形式由 $\iota_V\omega=-\lambda$ 确定；在 $Z$ 外它是普通辛形式，$d_b\omega=0$ 随之由稠密性成立。

反过来，$b$ 逆通过基向量的自然映射得到光滑 $\pi$；它在 $Z$ 外是闭辛形式的逆，满足 Jacobi。Jacobiator 的系数在整个图中光滑，又在稠密开集内为零，因此处处为零。顶幂从 $b$ 基底改回普通基底，恰乘上一个 $x$，且所乘余下的系数非零，给横截性。$\square$

这个 Poisson 结构称为**对数辛**：原本独立的法坐标 $x$ 在两侧可换成 $\log|x|$，可真正跨过 $x=0$ 的仍是原来的光滑结构，而不是这个对数坐标。

## 16.2　奇异层留下哪些几何数据

把（16.1）的系数在 $x=0$ 取值，记作 $\alpha_0,\beta_0$。由（16.2）闭性得
$$
d_Z\alpha_0=d_Z\beta_0=0,\qquad
\alpha_0\wedge\beta_0^{\,n-1}\ne0.
\tag{16.3}
$$
非零性来自 $\omega^{\wedge n}$ 的首项 $n(dx/x)\wedge\alpha\wedge\beta^{\,n-1}$；没有 $dx/x$ 的项在 $2n-1$ 维水平空间消失。这样的闭形式对叫做**余辛结构**。它使 $D=\ker\alpha_0$ 可积，因为对切于 $D$ 的 $U,V$，$\alpha_0([U,V])=-d_Z\alpha_0(U,V)=0$。而 $\beta_0|_D$ 在每张叶上非退化；（16.3）相当于这一点与 $\alpha_0\ne0$。在 $b$ 逆中，一张普通余切向量在 $x=0$ 拉回后没有 $dx/x$ 分量。收缩等式的 $dx/x$ 分量随即要求所得速度的水平分量落在 $D$；反过来，任意叶向分量可用 $\beta_0|_D$ 找到输入，故这些叶恰是 $Z$ 内的辛叶。

$\alpha_0$ 叫**余留**：若换成 $x'=u(x,y)x$，$u\ne0$，则
$$
\frac{dx'}{x'}=\frac{dx}{x}+d\log|u|.
$$
多出的只是普通形式，故 $dx/x$ 系数在 $Z$ 的限制不变。更具体地，把新旧分解的普通部分限制到 $Z$，有 $\beta'_0=\beta_0-d_Z(\log|u|_Z)\wedge\alpha_0$。此式可用 $\alpha$ 的同一普通延拓来比较两边；改用另一延拓若只增加一个 $dx'$ 分量，其与 $dx'/x'$ 的楔积为零；若改变随 $x'$ 消失的水平系数，只增加普通且拉回 $Z$ 为零的项。因此 $\beta_0|_D$ 也不变，但具体的 $\beta_0$ 可以随边界定义函数而改变。

## 16.3　消去法向的变化，再在叶内选坐标

**定理 16.2（局部 $b$ Darboux 形）。** 每个 $z\in Z$ 附近都有光滑坐标 $(x,\theta,q_1,p_1,\ldots,q_{n-1},p_{n-1})$，使 $Z=\{x=0\}$，且
$$
\omega=\frac{dx}{x}\wedge d\theta+\sum_{j=1}^{n-1}dq_j\wedge dp_j,\qquad
\pi=x\partial_x\wedge\partial_\theta+\sum_{j=1}^{n-1}\partial_{q_j}\wedge\partial_{p_j}.
\tag{16.4}
$$

**证明。** 先在原局部乘积中令 $\omega_0=(dx/x)\wedge\alpha_0+\beta_0$，把水平系数冻结在零层。如果 $\omega$ 闭，（16.2）给 $d_Z\alpha(x)=x\partial_x\beta(x)$。因而一形式
$$
\gamma(x)=\int_0^x\frac{\alpha(s)-\alpha_0}{s}\,ds
$$
在 $x=0$ 是光滑的，且 $\gamma|_{x=0}=0$；其水平外微分等于 $\beta(x)-\beta_0$，由对上式在 $s$ 上积分直接得到。法向导数则给 $(dx/x)\wedge(\alpha(x)-\alpha_0)$。合起来 $d_b\gamma=\omega-\omega_0$。

用 $\omega_\tau=\omega_0+\tau d_b\gamma$（$0\le\tau\le1$）连接两形式。它们在零层的 $b$ 纤维上相同，故缩小原坐标域后可令全程非退化。在 $b$ 切丛内解 $\iota_{V_\tau}\omega_\tau=-\gamma$。$V_\tau$ 的普通场切向并在 $Z$ 为零；局部把定义域缩到 $z$ 附近便可令流 $\varphi_\tau$ 存在到 $\tau=1$，因为在 $z$ 有整个时段的静止解，邻近初值连续依赖于它。流保持 $Z$，在 $Z$ 外用含时拉回公式得到 $\frac{d}{d\tau}\varphi_\tau^*\omega_\tau=0$，在 $Z$ 处等式由 $b$ 光滑性延拓。于是 $\varphi_1^*\omega=\omega_0$，可在冻结模型上找坐标再传回。

在 $Z$ 内，$\alpha_0$ 闭且不为零，故局部写为 $d\theta$。存在唯一向量场 $R$ 满足 $\alpha_0(R)=1$、$\iota_R\beta_0=0$：$\beta_0$ 的核是一条线，$\alpha_0$ 在这条线上非零，因此可以核内归一。Cartan 公式说明它保持 $\alpha_0,\beta_0$。在 $\theta=\theta(z)$ 的叶内用普通 Darboux 定理选 $q_j,p_j$；当 $n=1$ 时叶是零维，无需坐标。沿 $R$ 的流平移这些坐标，便得到一张以 $\theta$ 为时间的图，其中 $\beta_0$ 没有 $d\theta$ 分量，且水平系数不随 $\theta$ 变。将这张图沿法向常值延伸，便把 $\omega_0$ 写成（16.4）。以负收缩约定逐对反演得到 $\pi$ 的式子。$\square$

**例 16.3。** 从（16.4）能直接看出：$Z$ 内的叶固定 $\theta$，维数是 $2n-2$；穿到任一侧，失去的一对方向恢复，并且 $\{\log|x|,\theta\}=1$。若法向系数变成 $x^2$，其顶幂零点不再横截，不能用这次换基把它变成非退化结构。上述模型与更广泛的结果可对照 [Guillemin、Miranda 与 Pires 的原论文](https://doi.org/10.1016/j.aim.2014.07.032)。

## 16.4　习题

<div data-mb-exercise="ch16-ex01">

**1.** 在二维局部坐标 $(x,\theta)$ 中，令 $\pi=x a(\theta)\partial_x\wedge\partial_\theta$，其中 $a$ 光滑且从不为零。求 $b$ 辛逆和余留；写出局部替代角坐标，并解释当 $\theta$ 模 $1$ 时为何这个实坐标未必能取成全局函数。

</div>

<div data-mb-exercise="ch16-ex02">

**2.** 取 $\pi=x^2\partial_x\wedge\partial_\theta+\partial_q\wedge\partial_p$。计算普通秩、顶幂零阶与 $b$ 秩，说明「只降两秩」为何不足以推出定理 16.2。

</div>

<div data-mb-exercise="ch16-ex03">

**3.** 验证 $\omega=(dx/x)\wedge(d\theta+x q\,dp)+(1+x)dq\wedge dp$ 在 $|x|<1/2$ 是 $b$ 辛形式。计算正文的 $\gamma$；不解流方程，直接构造一个固定零层的坐标变换，将冻结形式拉回为此 $\omega$。

</div>

<div data-mb-exercise="ch16-ex04">

**4.** 对模型 $\omega=(dx/x)\wedge d\theta+dq\wedge dp$，换定义函数 $x'=e^q x$。分别写出两套横截数据与归一向量场 $R$，说明为何叶内辛形式相同而 $R$ 不同。

</div>

<div data-mb-exercise="ch16-ex05">

**5.** 把练习 16.3 的 $\alpha(x)$ 换成 $d\theta$，保留 $\beta(x)=(1+x)dq\wedge dp$。它是否仍非退化？在 $x\ne0$ 上反演后，算出 $(\theta,q,p)$ 的一个非零循环 Jacobiator，找出正好少掉的闭性项。

</div>

[本章习题解答](SOLUTIONS.md#第十六章)
