# 第六章　弯曲的面上，奇性仍然只指向法线吗

第五章的平面密度沿切向振荡会互相抵消，沿法向却不会。若把平面弯成一条抛物线，法线在每一点都不同；把整条曲线的频谱一起看，反而容易误判某个点的方向。本章只截取一个小片，先排除与当地法线不同的方向，再用守恒的 Fourier 平方积分证明：法线确实不能排除。

## 6.1 图形密度与法向

令 $U\subset\mathbb R^d$ 为开集，$\varphi\in C^\infty(U)$ 为实值函数，图形 $\Sigma$ 由 $y=\varphi(x)$ 给出。这里 $x$ 是曲面参数，$y$ 是额外的坐标；它们的频率分别记为 $\xi\in\mathbb R^d$ 与 $\tau\in\mathbb R$。对 $a\in C^\infty(U)$ 定义图形上的分布
$$
\langle T_{a,\varphi},f\rangle=\int_U a(x)f(x,\varphi(x))\,dx.
\tag{6.1}
$$
它常写成 $a(x)\delta(y-\varphi(x))$。定义中的测度是 $dx$；若要用欧氏曲面面积测度，应在 $a$ 中乘入 $\sqrt{1+|\nabla\varphi|^2}$。这个光滑正因子不改变密度的支撑。式（6.1）在测试函数的每个固定紧支撑上由其最大模控制，因此确为分布。

**定义 6.1（图形的非零余法向）。** 在 $q=(x,\varphi(x))$ 处，让所有切向向量 $(h,\nabla\varphi(x)\cdot h)$ 取遍。消去每一个切向向量的非零协向量恰为
$$
(\xi,\tau)=\lambda(-\nabla\varphi(x),1),\qquad \lambda\in\mathbb R\setminus\{0\}.
$$
第一个分量来自沿图形走一步时高度也会变。这里只比较协向量在切向上的作用；在欧氏空间中，也可以把它画成与曲面垂直的箭头。

**引理 6.2（没有驻点的方向快降）。** 设 $A\in C_c^\infty(U)$。对 $(\xi,\tau)\ne0$ 写 $r=|(\xi,\tau)|$、$\omega=(\omega_\parallel,\omega_\perp)=(\xi,\tau)/r$。若在 $A$ 的支撑与一族紧的单位方向上有 $|\omega_\parallel+\omega_\perp\nabla\varphi(x)|\ge c>0$，则积分
$$
I(\xi,\tau)=\int_U A(x)e^{-i(x\cdot\xi+\tau\varphi(x))}\,dx
$$
在这些方向上关于 $r$ 一致快降。

**证明。** 相位 $\Phi_\omega(x)=x\cdot\omega_\parallel+\omega_\perp\varphi(x)$ 的梯度正是给定向量。紧致性保证在支撑的一个共同邻域上梯度仍与零有正距离。令 $b_\omega=\nabla\Phi_\omega/|\nabla\Phi_\omega|^2$，就有 $b_\omega\cdot\nabla e^{-ir\Phi_\omega}=-ir e^{-ir\Phi_\omega}$。分部积分一次，把 $b_\omega\cdot\nabla$ 移到振幅上，得到
$$
I(\xi,\tau)=\frac1{ir}\int_U \operatorname{div}(A b_\omega)e^{-ir\Phi_\omega}\,dx .
$$
没有边界项，因为振幅及所得振幅都紧支撑于原支撑。重复 $N$ 次所得振幅仍光滑，各阶导数所用的界在方向族上一致：分母有正下界，分子的导数在固定紧集上有界。故 $r\ge1$ 时有 $C_Nr^{-N}$，而 $r\le1$ 时由 $\|A\|_{L^1}$ 控制。若振幅还依赖实参数，只要共同支撑与所需的各阶 $x$ 导数界一致，同一证明仍适用。

## 6.2 排除非余法向，留下全部余法向

**定理 6.3（密度的全部波前方向）。** 对式（6.1）有
$$
\operatorname{WF}(T_{a,\varphi})=
\{((x,\varphi(x)),\lambda(-\nabla\varphi(x),1)):
x\in\operatorname{supp}a,\ \lambda\ne0\}.
\tag{6.2}
$$
这里 $\operatorname{supp}a$ 是相对于 $U$ 的支撑闭集，不是 $a(x)\ne0$ 的点集。

**证明。** 图形外及 $a$ 的支撑外局部没有这个分布。若在 $x_0$ 处有 $\xi_0+\tau_0\nabla\varphi(x_0)\ne0$，在该点附近选小窗 $\chi(x,y)$，并取 $(\xi_0,\tau_0)$ 周围的窄锥。令 $A(x)=a(x)\chi(x,\varphi(x))$，则 $\widehat{\chi T_{a,\varphi}}=I$。位置与方向都取得足够小，可以使引理 6.2 的梯度下界一致成立，故这个方向不在波前集。

反过来，设 $x_0\in\operatorname{supp}a$，取一个余法向 $(\xi_0,\tau_0)$，所以 $\tau_0\ne0$。假设有见证小窗与开锥把它排除。在其开锥中再取一个仍含该方向的小锥 $\Gamma$，使其方向闭包留在原锥内。把小窗进一步缩到 $q=(x_0,\varphi(x_0))$ 附近。由第五章推论 5.2，$\widehat{\chi T_{a,\varphi}}$ 在 $\Gamma$ 内快降；同时可保证对所有 $x\in\operatorname{supp} A$，与 $\tau_0$ 同号的单位余法向都落在 $\Gamma$ 内。新窗在 $q$ 附近恒为 $1$，故 $A$ 不恒为零。

现在固定 $\tau$ 与 $\tau_0$ 同号。在方向球面上的对应闭半球（连赤道也算）去掉 $\Gamma$ 后，剩余方向是紧集，而且对于每个 $x\in\operatorname{supp} A$ 都不是余法向。赤道上 $\omega_\perp=0$，此时 $\omega_\parallel$ 的模为 $1$。于是引理 6.2 给出锥外快降；合并锥内快降，得到对任意 $N$ 和这一侧所有 $\tau$ 的一致估计
$$
|I(\xi,\tau)|\le C_N(1+|(\xi,\tau)|)^{-N}\qquad(\xi\in\mathbb R^d).
$$
平方后对 $\xi$ 积分，再令 $\xi=(1+|\tau|)z$，积分至多为 $C'_N(1+|\tau|)^{d-2N}$（取 $2N>d$；用 $1+|(\xi,\tau)|\ge (1+|\xi|+|\tau|)/2$）。这随 $|\tau|$ 趋于无穷而趋零。但对固定 $\tau$，$I(\xi,\tau)$ 是 $A(x)e^{-i\tau\varphi(x)}$ 对 $x$ 的 Fourier 变换。用与本书约定相符的 Plancherel 等式，所求平方积分恒等于
$$
\int_{\mathbb R^d}|I(\xi,\tau)|^2\,d\xi=(2\pi)^d\int_U|A(x)|^2\,dx>0.
$$
矛盾，因而所选余法向不能被排除。这个论证无需猜测哪一条固定射线上的振荡最慢。

**例题 6.4（抛物线的法向随点而转）。** 若 $d=1$、$\varphi(x)=x^2$，单位密度在 $(0,0)$ 只有竖直的两个方向，在 $(1,1)$ 则只有与 $(-2,1)$ 平行的方向。若一项变化的密度只在 $x>1$ 一侧有值，它仍可能在 $(1,1)$ 保留两个法向：需要检查的是 $1$ 是否属于它的支撑。

## 6.3 跨过曲面有跳跃，方向仍然一样吗

**命题 6.5（图形另一侧的指标函数）。** 令 $u(x,y)=\mathbf 1_{\{y>\varphi(x)\}}$，视为 $U\times\mathbb R$ 上的局部可积分布。它的波前集是整个图形 $\Sigma$ 的非零余法向集合。

**证明。** 图形外它局部恒定。沿 $y$ 求分布导数并对 $y$ 积分，得到 $\partial_y u=T_{1,\varphi}$。定理 6.3 和第五章命题 5.5 因而把全部余法向放进 $\operatorname{WF}(u)$。

为证明反向包含，取邻域小窗 $\chi$，并设 $s=y-\varphi(x)$。局部 Fourier 变换写成
$$
\widehat{\chi u}(\xi,\tau)=\int_0^\infty e^{-is\tau}
\left(\int_U\chi(x,s+\varphi(x))e^{-i(x\cdot\xi+\tau\varphi(x))}\,dx\right)ds.
$$
这里 $s$ 限在固定有界区间，振幅的 $x$ 支撑以及各阶 $x$ 导数界可对该区间统一选取。对非余法向取小窗与窄锥后，对内积分用引理 6.2；外积分长度有界，便仍得快降。这就证明没有别的方向。几何上，结果只要求光滑图形与横跨图形的变化，不要求全域有一张图形坐标。对交换坐标或正交旋转可直接把频率代入 Fourier 积分，检验切向与余法向一同改变；本章没有假设或证明任意非线性换坐标的波前变换法则。可将本章的直接证明和 [Melrose 的微局部分析讲义](https://math.mit.edu/~rbm/18.157-F09/18.157-F09.html) 中的余法向语言对照阅读。

## 习题

[查看本章题解](SOLUTIONS.md#第六章)

<div data-mb-exercise="ch06-ex01">

**练习 6.1**　取仿射图形 $y=b\cdot x+c$ 与光滑紧支撑密度 $a$。求图形分布的全局 Fourier 变换。若 $\int a=0$ 而 $a$ 不恒为零，给出趋向余法向的频率序列，说明恰沿一条射线的零值不足以排除该方向；说明同一论证如何用在非零的局部振幅上。

</div>

<div data-mb-exercise="ch06-ex02">

**练习 6.2**　把平面半径 $R>0$ 的圆周弧长测度视为分布。用局部图形求它在 $(0,R)$ 和 $(R/\sqrt2,R/\sqrt2)$ 处的波前方向，并核对与各自的切向量配对时得零。

</div>

<div data-mb-exercise="ch06-ex03">

**练习 6.3**　对抛物线 $y=x^2$ 上的密度 $a(x)=x$，解释原点的两个法向为什么都在波前集。再选一扇关于 $x$ 为偶函数的窗口 $\chi(x,y)$，说明局部 Fourier 变换为何在 $\xi=0$ 上反而恒为零。

</div>

<div data-mb-exercise="ch06-ex04">

**练习 6.4**　对整数 $k\ge1$，求局部可积函数 $(y-\varphi(x))_+^k$ 的波前集。分别证明全部余法向确实存在，以及非余法向没有奇性。

</div>

<div data-mb-exercise="ch06-ex05">

**练习 6.5**　在二维图形上令 $X=\partial_x+\varphi'(x)\partial_y$。求 $XT_{a,\varphi}$。比较 $a=1$ 与 $a=x^2$ 时，$XT_{a,\varphi}$ 在图形参数 $x=0$ 的点有没有波前方向。

</div>
