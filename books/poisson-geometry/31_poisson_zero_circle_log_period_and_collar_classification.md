# 第三十一章　把整条切口挪歪，零圈的对数周期仍不会动

把同一条零圈附近的领圈画薄一点，最高发散项的系数会随刻度变。若切口甚至不是平行圆，这些系数就更不宜直接比较。对数项有一个特别处：用 $\epsilon$ 或用 $\epsilon$ 乘一个光滑正函数作下限，两者的对数只差一个有界项。这个区别足以给出整条高阶零圈的局部分类。

**先修。** [高阶零圈的双侧正规形](30_higher_order_poisson_zero_circles_and_angular_normal_form.md)。本章只比较带标号的一条零圈的领圈芽，并要求保圈、保持余定向及圆周定向；不是对整张闭曲面的分类。

## 31.1　从一侧环带的发散中读出一个周期

在上一章局部式 $\omega=x^{-m}a(x,\theta)\,dx\wedge d\theta$ 中，固定外圈 $x=r>0$，考察

$$
\mathcal A(\varepsilon)=\int_{\varepsilon<x<r}\omega,\qquad \varepsilon\downarrow0.
$$

将 $a(x,\theta)=\sum_{j=0}^{m-1}a_j(\theta)x^j+x^m R(x,\theta)$ 代入。对 $j\le m-2$，$x^{j-m}$ 积分给负幂；$j=m-1$ 给 $\log(1/\varepsilon)$，余项有界。于是

$$
\mathcal A(\varepsilon)=
\sum_{j=0}^{m-2}\frac{\int_0^{2\pi}a_j(\theta)\,d\theta}{m-1-j}\,
\varepsilon^{j-m+1}
\mathcal R\,\log(1/\varepsilon)+O(1),\qquad
\mathcal R=\int_0^{2\pi}a_{m-1}(\theta)\,d\theta=2\pi\rho. \tag{31.1}
$$

$\mathcal R$ 称为**对数周期**。它是角平均中留下的 $\rho$ 乘以统一的圆周归一化，不是零圈上一点的 Taylor 系数。

## 31.2　切口可随角度转动、随阈值变形

设改用另一领圈的法向坐标 $\widetilde x(x,\theta)$。保圈且保持余定向，意味着 $\widetilde x=x\,g(x,\theta)$，其中 $g$ 光滑且 $g(0,\theta)>0$。圆周同时重新参数化也没有妨碍，在旧坐标里新内切口就是水平值 $\widetilde x=\varepsilon$。由隐函数定理可写成

$$
x=x_\varepsilon(\theta)=\varepsilon\,\beta(\varepsilon,\theta),
\qquad \beta(0,\theta)=1/g(0,\theta)>0,
$$

其中 $\beta$ 在零附近光滑，沿紧圆周一致有界且有正下界。若外切口也换了，差别只涉及远离零圈的固定区域，贡献是常数。因此只需在旧坐标里比较两份内切口。

对 $j\le m-2$，比较所产生的差是某个固定倍数乘

$$
\varepsilon^{j-m+1}
\int_0^{2\pi}a_j(\theta)
\left(\beta(\varepsilon,\theta)^{j-m+1}-1\right)\,d\theta.
$$

其中积分是 $\varepsilon$ 的光滑函数；在零点取有限阶 Taylor 展开，与外面的负幂相乘只能给其他负幂与 $O(1)$，不会给对数。对 $j=m-1$，下限改动后的差是 $\pm\int a_{m-1}(\theta)\log\beta(\varepsilon,\theta)d\theta$（正负依取差顺序），统一有界。光滑余项的改动也有界。故新的比较仍有 (31.1) 的形式，但对数的系数 $\mathcal R$ 完全相同。

有限个不同负幂、对数与有界量的渐近分解中，所有发散系数唯一：从最高负幂起依次消去，最后除以 $\log(1/\varepsilon)$。因此，不能把某个被换坐标改变的负幂误算成对数周期的一部分。这也说明如果两个领圈由所允许的 Poisson 微分同胚互相拉回，其 $\mathcal R$ 必须相同。

## 31.3　同一个阶数与对数周期可以拼成同一个领圈

**定理 31.1。** 对两个满足上一章正系数条件、且 $m\ge2$ 的高阶零圈领圈芽，存在保持余定向与圆周定向的 Poisson 微分同胚，当且仅当阶数 $m$ 和对数周期 $\mathcal R$ 相同。

**证明。** 阶数在光滑微分同胚下不变：零圈的定义函数只乘以非零光滑因子，面积双向量坐标变换也只引入非零因子；对数周期的必要性由上一节给出。

充分性从上一章正规形出发，两个模型均可写为 $(b_0x^{-m}+\rho x^{-1})\,dx\wedge d\theta$，同一 $\mathcal R$ 意味着同一 $\rho$。取 $x\mapsto\lambda x$，$\lambda>0$，拉回时首项系数变为 $b_0\lambda^{1-m}$，而 $dx/x$ 项不变。用 $\lambda=b_0^{1/(m-1)}$，就把首项统一成一。同一正规形的等价复合回去即得所需坐标。$\square$

若额外要求法向微分为恒等，最后的缩放未必允许；本定理没有把那条附加约束偷偷放进去。对 $m=1$，首项自己就是对数项，缩放也不能改变它，这与低阶零圈的余留周期结论相合。

## 习题

[查看本章题解](SOLUTIONS.md#第三十一章)

<div data-mb-exercise="ch31-ex01">

**练习 31.1。** 对 $m=3$ 的正规形 $(b_0/x^3+\rho/x)\,dx\wedge d\theta$，算出固定外圈 $r$ 到内圈 $\varepsilon$ 的完整积分。

</div>

<div data-mb-exercise="ch31-ex02">

**练习 31.2。** 在上一题中将内圈换成 $x=\varepsilon c(\theta)$，$c$ 是光滑正周期函数。写出 $\varepsilon^{-2}$ 与 $\log(1/\varepsilon)$ 的新系数，并指出哪个一般会变。

</div>

<div data-mb-exercise="ch31-ex03">

**练习 31.3。** 给出将 $(5/x^2+3/x)\,dx\wedge d\theta$ 拉回到 $(2/x^2+3/x)\,dx\wedge d\theta$ 的一个领圈芽。它在法向上是否切于恒等？

</div>

<div data-mb-exercise="ch31-ex04">

**练习 31.4。** 两个四阶模型分别为 $(1/x^4+1/x)\,dx\wedge d\theta$ 与 $(2/x^4+2/x)\,dx\wedge d\theta$。证明不允许用任意弯曲的光滑领圈变换把它们认作相同。

</div>

<div data-mb-exercise="ch31-ex05">

**练习 31.5。** 对 $m=1$，解释为什么 $x\mapsto\lambda x$ 不能归一 $b_0$。若仍取 $a>0$，对数周期是否可能为零？

</div>
