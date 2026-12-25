# 第五十三章　Poincaré 留数与平面射影曲线上的微分

在复平面上，留数是从 $dt/t$ 前取出的一个数。在 $n$ 维复流形中，若极点沿一张光滑超曲面分布，横向的小圆周仍然只看 $dt/t$，而前面留下的是切向的 $n-1$ 形式。重要的是：换一张图以后，做这一圈积分所得的对象不变。三次曲线提供了一个马上能检验的例子：同一个形式，有时分母里是一个偏导，有时是另一个；到无穷远处，连坐标也要一并换掉。

## 53.1　只有横向对数项留下来

设 $Y$ 是 $n\ge1$ 维复流形，$X$ 是其光滑闭超曲面。在 $p\in X$ 附近，取局部全纯方程 $f=0$，要求 $df(p)\ne0$，并缩小邻域使其在 $X$ 上处处非零。全纯顶形式 $\Omega$ 在 $Y\setminus X$ 上给定。若 $f\Omega$ 在该邻域全纯延拓，则说 $\Omega$ **沿 $X$ 至多有一阶极点**；任一其他光滑局部方程 $f'$ 与 $f$ 相差一个非零全纯因子，所以条件内在。后一个事实可用坐标 $t=f$ 证明：$f'(0,z')=0$ 允许按 $t$ 展开并提出 $t$，而 $df'$ 沿 $X$ 非零保证余因子不为零。

记 $\eta=f\Omega$ 的全纯延拓。令 $v_1,\ldots,v_{n-1}\in T_pX$，取 $\nu\in T_pY$ 满足 $df(p)\nu=1$，定义
$$
  (\operatorname{Res}_X\Omega)_p(v_1,\ldots,v_{n-1})
                  =\eta_p(\nu,v_1,\ldots,v_{n-1}).
\tag{53.1}
$$
两种 $\nu$ 相差一个 $T_pX$ 中的向量，交替的 $n$ 线性式在 $n$ 个切于 $X$ 的向量上为零，所以选哪一个 $\nu$ 都一样。若 $f'=uf$，沿 $X$ 有 $df'=u\,df$ 及 $\eta'=u\eta$，可以取 $\nu'=\nu/u(p)$ 来抵消 $u(p)$。这就证明它与局部方程和坐标无关。

换到 $t=f,z'=(z_2,\ldots,z_n)$ 的局部坐标中，可写
$$
       \Omega=\frac{dt}{t}\wedge h(t,z')\,dz_2\wedge\cdots\wedge dz_n.
$$
(53.1) 变成 $h(0,z')\,dz_2\wedge\cdots\wedge dz_n$，因而是全纯的 $n-1$ 形式。逐点固定 $z'$，这个系数正是 $h(t,z')\,dt/t$ 的一维 Cauchy 留数。若局部留数为零，$h$ 含因子 $t$，于是 $\Omega$ 无极点；反之全纯顶形式没有留数。局部给定 $X$ 上的任一全纯 $n-1$ 形式，令 $h$ 与 $t$ 无关便可举升出 $\Omega$，但这一步并不自动给出全局举升。

在一组一般坐标 $z=(z_1,\ldots,z_n)$ 中，令 $\Omega=g\,dz_1\wedge\cdots\wedge dz_n/f$。在 $f_{z_j}\ne0$ 的点，选 $\nu=(f_{z_j})^{-1}\partial/\partial z_j$，计算得到
$$
  \operatorname{Res}_X\Omega
       =\left.(-1)^{j-1}\frac{g}{f_{z_j}}\,
             dz_1\wedge\cdots\wedge\widehat{dz_j}\wedge\cdots\wedge dz_n\right|_X.
\tag{53.2}
$$
帽子表示省去那项，右端只对 $X$ 的切向量取值。分母可以在别处消失，但只要还有一个非零偏导，就可改用那一列；(53.1) 保证两式相合。

## 53.2　从一个齐次分式制造全局形式

设 $X=\{F=0\}\subset\mathbb P^n$ 是[第五十二章](52_smooth_projective_hypersurfaces_and_adjunction.md)意义下的非空光滑超曲面，方程次数 $d\ge1$。取 $m=d-n-1$。当 $m\ge0$，对任一 $m$ 次齐次多项式 $G$，在图 $U_i$ 上设
$$
                \Omega_i=\frac{G(\sigma_i)}{F(\sigma_i)}\,\omega_i,
\tag{53.3}
$$
其中 $\omega_i=\sigma_i^*\Theta$ 是[第五十一章](51_canonical_bundle_and_fubini_study_form.md)构造的局部顶形式。由 $\sigma_j=a\sigma_i$ 与 $\omega_j=a^{n+1}\omega_i$，右端换图乘 $a^{m-d+n+1}=1$，所以这些是全局的同一个亚纯 $n$ 形式，且仅沿 $X$ 至多一阶有极点。由 (53.1) 它给一个 $\alpha_G=\operatorname{Res}_X\Omega_i\in H^0(X,K_X)$。在每点，(53.2) 的非零偏导和余下坐标给一个不消失的局部标架，乘数就是 $G(\sigma_i)$ 乘一单位。因此 $\alpha_G$ 在哪里为零、局部消失阶为何，都由 $G(\sigma_i)|_X$ 给出。

如果 $\alpha_G$ 恒为零，上一节的局部判据使整个 $\Omega_i$ 没有极点，故它是 $\mathbb P^n$ 上的全局全纯顶形式。第五十、五十一章的负次数截面计算给出这样的形式只能为零。于是 $G$ 在 $F\ne0$ 的非空开集上为零，由恒等原理 $G=0$。因此 $G\mapsto\alpha_G$ 为单射；这一步没有声称每个全纯顶形式都来自 (53.3)。

## 53.3　为什么三次平面曲线有不消失的微分

取 $n=2,d=3$，则可用 $G=1$。留数是全局全纯一形式，且处处非零，与伴随公式给出的典范丛平凡一致。比如 Fermat 三次式 $F=Z_0^3+Z_1^3+Z_2^3$。在 $Z_0=1$ 中取 $x=Z_1/Z_0,y=Z_2/Z_0$，令 $f=1+x^3+y^3$。在 $y\ne0$ 处得到 $-dx/(3y^2)$；若 $y=0$，则 $x^3=-1$，应换成 $dy/(3x^2)$。两种写法在重叠处相等，因为限制于曲线切空间时 $3x^2\,dx+3y^2\,dy=0$。

无穷远处 $Z_0=0$ 的各点满足 $Z_1\ne0$。在那张图令 $u=Z_0/Z_1,v=Z_2/Z_1$，局部方程变成 $u^3+1+v^3=0$，而 $\omega_1=-du\wedge dv$。在 $u=0$ 时 $v^3=-1$，由 (53.2) 得 $du/(3v^2)$，同样全纯且非零。看似奇异的两个分母都只是某张图上选择偏导的结果。

同样对次数 $d\ge3$ 的光滑平面射影曲线，次数 $d-3$ 齐次单项式有 $\binom{d-1}{2}$ 个，单射给出至少这么多线性独立的全纯一形式。要将这个下界提升为等号，需要另证明全局截面可举升，不能把局部 (53.2) 当成全局举升结论。

## 习题

<div data-mb-exercise="ch53-ex01">

**练习 53.1。** 设 $X=\{z=xy\}\subset\mathbb C^3$，$g$ 为全纯函数。对 $\Omega=g\,dx\wedge dy\wedge dz/(z-xy)$ 用 $\partial_z$ 计算留数。再在 $y\ne0$ 处改用 $\partial_x$ 算一次，并用 $dz=y\,dx+x\,dy$ 验证符号相合。

</div>

<div data-mb-exercise="ch53-ex02">

**练习 53.2。** 在 Fermat 三次曲线的 $Z_0=1$ 图上，选择 $a^3=-1$ 的一点 $(a,0)$。证明 $y$ 在该点是好坐标，用 $y$ 展开 $x$ 至首次出现非常数项，并求全局留数一形式在该点关于 $dy$ 的系数。

</div>

<div data-mb-exercise="ch53-ex03">

**练习 53.3。** 设 $C=\{Z_0^4+Z_1^4+Z_2^4=0\}\subset\mathbb P^2$。取 $G=Z_0$，列出对应留数一形式的全部零点，并证明每个零点都是一阶。

</div>

<div data-mb-exercise="ch53-ex04">

**练习 53.4。** 对 Fermat 四次曲面 $S=\{\sum_{k=0}^3 Z_k^4=0\}\subset\mathbb P^3$，给出由 $G=1$ 得到的全局留数二形式。在 $Z_0=1$ 图里，以 $x_j=Z_j/Z_0$ 为记号，求该形式在 $(x_1,x_2,x_3)=(a,0,0)$、$a^4=-1$ 处的局部写法与数值系数。

</div>

<div data-mb-exercise="ch53-ex05">

**练习 53.5。** 在节点 $X=\{xy=0\}\subset\mathbb C^2$ 的光滑部分，对 $\Omega=dx\wedge dy/(xy)$ 分别沿两条坐标轴取留数。各留数在本支的原点有何奇性？为什么不反驳 (53.1) 的全纯性？

</div>

[本章习题解答](SOLUTIONS.md#第五十三章)
