# 习题解答

## 第一章

<div data-mb-solution="pe01-rescaling-answer" data-mb-for="pe01-rescaling">

**解答 1.1。** 令 $s=t/c$。求导得 $\widehat\gamma'(t)=\gamma'(s)$，所以仍为单位速度，并且切线角可取 $\widehat\theta(t)=\theta(t/c)$。于是 $\widehat\kappa(t)=\kappa(t/c)/c$。换元 $dt=c\,ds$ 得

$$
\widehat E=\frac12\int_0^{cL}\frac{\kappa(t/c)^2}{c^2}\,dt
=\frac{E}{c}.
$$

若原曲线的首尾位置和切向量都相接，则放大后的曲线也满足这两个条件。首尾角度的差仍是 $\widehat\theta(cL)-\widehat\theta(0)=\theta(L)-\theta(0)$，所以转数不变。放大同一形状会减小弯曲能，比较能量时需要固定长度。

</div>

<div data-mb-solution="pe01-round-circle-answer" data-mb-for="pe01-round-circle">

**解答 1.2。** 对转数 $m\ne0$，取匀速角度 $\theta(s)=\theta(0)+2\pi ms/L$。其有向曲率为 $2\pi m/L$，半径为 $L/(2\pi|m|)$，能量为 $2\pi^2m^2/L$。

| 转数 | 半径 | 有向曲率 | 弯曲能 |
| --- | --- | --- | --- |
| $1$ | $L/(2\pi)$ | $2\pi/L$ | $2\pi^2/L$ |
| $-1$ | $L/(2\pi)$ | $-2\pi/L$ | $2\pi^2/L$ |
| $2$ | $L/(4\pi)$ | $4\pi/L$ | $8\pi^2/L$ |

相反方向的单圈运动只交换有向曲率的符号，曲率平方保持。固定总材料长度时，走两圈需要把半径减半，所以曲率大小翻倍，弯曲能变为四倍。

</div>

<div data-mb-solution="pe01-angle-perturbation-answer" data-mb-for="pe01-angle-perturbation">

**解答 1.3。** 对 $0\le s\le L/2$，有 $\theta(s+L/2)=\theta(s)+\pi$，所以后半段的切向量恰为对应前半段切向量的相反向量。两段位移积分相消，故曲线首尾相接。首尾角差 $\theta(L)-\theta(0)=2\pi$，故首尾切线相同且转数为 $1$。

由 $\theta'(s)=2\pi/L+(4\pi\varepsilon/L)\cos(4\pi s/L)$，余弦在整区间的积分为零，平方的积分为 $L/2$，所以

$$
E=\frac{2\pi^2}{L}+\frac{4\pi^2\varepsilon^2}{L}.
$$

它只在 $\varepsilon=0$ 时等于下界。参数条件 $|\varepsilon|<1/2$ 也保证 $\theta'>0$，所以这些扰动保持有向曲率为正。

</div>

<div data-mb-solution="pe01-zero-turn-answer" data-mb-for="pe01-zero-turn">

**解答 1.4。** 可取

$$
\theta(s)=
\begin{cases}
4\pi s/L,&0\le s\le L/2,\\
4\pi-4\pi s/L,&L/2\le s\le L .
\end{cases}
$$

两段在 $L/2$ 的角度都为 $2\pi$，所以切向量连续。前半段用 $\theta$ 换元，位移为 $(L/4\pi)\int_0^{2\pi}(\cos u,\sin u)\,du=0$。后半段反向换元，位移仍为同一个零向量。因此半程和终点都回到起点。角度首尾均为 $0$，所以首尾切线一致且转数为零。除了接缝处，$|\theta'|=4\pi/L$，因此几乎处处曲率平方等于 $(4\pi/L)^2$，得 $E=8\pi^2/L$。

</div>

<div data-mb-solution="pe01-semicircle-answer" data-mb-for="pe01-semicircle">

**解答 1.5。** 闭合给出 $\int_0^L T(s)\,ds=0$，从而 $\int_0^L\langle e,T(s)\rangle\,ds=0$。如果这个点积处处非负，连续性迫使它处处为零。故 $T(s)$ 只能在两个值 $Je,-Je$ 中取值。由于 $T$ 连续且参数区间连通，它必须恒取其中一个值。由 $L>0$，这样的切向量积分是 $LJe$ 或 $-LJe$，都不为零，矛盾。

</div>

## 第二章

<div data-mb-solution="pe02-straight-data-answer" data-mb-for="pe02-straight-data">

**解答 2.1。** 因 $|D|=L$，命题 1.2 要求整个角度函数恒定，且其单位方向是 $(1,0)$。若固定的两个实数角分别为 $0,2\pi$，常函数无法同时满足两端值，所以可行集为空。若固定两个端点角都为 $2\pi$，唯一可行角度是常函数 $\theta\equiv2\pi$，相应曲线为向右的直线段，最小能量为零。两个问题中几何上读到的端点切向量都是 $(1,0)$，因为 $0$ 与 $2\pi$ 给出同一个单位向量。第一组数据还要求角度提升具有总变化 $2\pi$，而达到最大弦长的直线段没有这个变化。

</div>

<div data-mb-solution="pe02-symmetric-arc-answer" data-mb-for="pe02-symmetric-arc">

**解答 2.2。** 给定的角度满足 $\theta(0)=\alpha$、$\theta(L)=-\alpha$。令 $u=\alpha(1-2s/L)$，两项积分为

$$
\int_0^L(\cos\theta,\sin\theta)\,ds
=\frac{L}{2\alpha}\int_{-\alpha}^{\alpha}(\cos u,\sin u)\,du
=\left(\frac{L\sin\alpha}{\alpha},0\right).
$$

故曲线可行。对任意相同端点角的候选者，$\int_0^L\theta'=-2\alpha$，所以 Cauchy–Schwarz 给出 $E\ge2\alpha^2/L$。给定函数的导数为常数 $-2\alpha/L$，取到下界。等号要求导数几乎处处等于这个常数，结合固定起值 $\alpha$ 用积分重建就只得到这一个角度函数，因而极小者唯一。

</div>

<div data-mb-solution="pe02-two-directions-answer" data-mb-for="pe02-two-directions">

**解答 2.3。** 由行列式的双线性，

$$
\det(B_\theta h_1,B_\theta h_2)
=\int_0^L\int_0^L h_1(s)h_2(t)\det(N_\theta(s),N_\theta(t))\,dt\,ds.
$$

法向量为单位切向量统一转角 $\pi/2$ 的结果，故行列式为 $\sin(\theta(t)-\theta(s))$。若两权都为正，则 $s<L/4<3L/4<t$，从而 $0<\theta(t)-\theta(s)<\pi/2$，这个正弦严格为正。两权都非负，且各自在某个小区间严格为正，所以积分在某个正面积矩形中严格为正，在其他地方非负，故行列式为正。

</div>

<div data-mb-solution="pe02-pendulum-control-answer" data-mb-for="pe02-pendulum-control">

**解答 2.4。** 第一积分为 $\frac12(\theta')^2-F\cos\theta=-F\cos\theta_0$。在 $\theta=\pi$ 或 $-\pi$ 处，左侧至少为 $F$。因为 $0<\theta_0<\pi$，有 $-F\cos\theta_0<F$，与守恒量矛盾。连续性保证由 $\theta_0$ 出发的解始终在 $(-\pi,\pi)$ 内。再由动能非负可得 $\cos\theta\ge\cos\theta_0$。余弦在 $[0,\pi]$ 上严格递减且为偶函数，故 $|\theta(s)|\le\theta_0$。

</div>

<div data-mb-solution="pe02-reflection-answer" data-mb-for="pe02-reflection">

**解答 2.5。** 变换 $\widetilde\theta=-\theta$ 将实角度端点变成 $-\alpha,-\beta$，且 $T_{\widetilde\theta}=(\cos\theta,-\sin\theta)$，所以位移从 $(D_x,D_y)$ 变成 $(D_x,-D_y)$。反变换仍是取负，故在两个可行集之间给出双射。又因 $\widetilde\theta'=-\theta'$，能量相同，最小者随双射对应。

若原最小者满足 $\theta''=-\lambda_1\sin\theta+\lambda_2\cos\theta$，则

$$
\widetilde\theta''=-\theta''
=\lambda_1\sin\theta-\lambda_2\cos\theta
=-\lambda_1\sin\widetilde\theta-\lambda_2\cos\widetilde\theta.
$$

所以所求乘子是 $(\lambda_1,-\lambda_2)$。因反射后的角度仍非常数，由定理 2.3 的唯一性，这就是对应于反射数据的乘子。

</div>
