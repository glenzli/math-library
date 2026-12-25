# 第三十五章　两条视界的半径并到一起，中间为什么仍有一段有限距离

把[上一章](34_schwarzschild_de_sitter_horizon_roots_and_relative_surface_gravity.md)的质量推到临界值时，黑洞视界和宇宙学视界的半径读数越来越接近。若只看 $r_c-r_b$，容易以为中间一切都一起消失；但径向度规系数此时又在变大。用一把随根距缩放的坐标尺重看静态区，可以算出一段非零的固有距离，并得到另一个清楚可写的极限时空。

## 35.1　先用两条根写度规，别急着让它们相等

固定 $\Lambda>0$，从 $0<M<M_e=1/(3\sqrt\Lambda)$ 向 $M_e$ 走。记两正根的中点和半差为
$$
 r_0=\frac{r_b+r_c}{2},\qquad \delta=\frac{r_c-r_b}{2}>0.
$$
第三根为 $-2r_0$。比较根关系得到 $3r_0^2+\delta^2=3/\Lambda$；因此 $\delta\to0$ 时 $r_0\to r_e=1/\sqrt\Lambda$。径向函数的分解是
$$
 F(r)=\frac{\Lambda}{3r}\big[\delta^2-(r-r_0)^2\big](r+2r_0).
 \tag{35.1}
$$
两个简单零点在这里同时显式出现。引入 $X=(r-r_0)/\delta\in(-1,1)$，将这段坐标区间固定下来。令
$$
 a_\delta(X)=\frac{3r_0+\delta X}{3(r_0+\delta X)},\qquad
 F=\Lambda\delta^2(1-X^2)a_\delta(X).
$$
$a_\delta$ 在闭区间上一致趋于一。若保留原 $t$，新的径向系数有有限极限，但时间系数含有 $\delta^2$，会失掉一个度规方向。于是同一时刻还要换成 $T=\Lambda\delta\,t$。

**定理 35.1（静态区的 Nariai 放大极限）。** 在坐标 $(T,X)$ 和原球面坐标中，度规在 $-1<X<1$ 的任意内紧集上光滑趋于
$$
 ds_{\rm N}^2=\frac1\Lambda
 \left[-(1-X^2)dT^2+\frac{dX^2}{1-X^2}+d\Omega^2\right].
 \tag{35.2}
$$
它是曲率半径同为 $1/\sqrt\Lambda$ 的二维 de Sitter 静态片和二球面的乘积，即 Nariai 几何的静态片。

**证明。** 用 $dr=\delta\,dX$、$dt=dT/(\Lambda\delta)$ 将 (35.1) 代入原度规，得到
$$
 ds^2=\frac1\Lambda
   \left[-(1-X^2)a_\delta\,dT^2+\frac{dX^2}{(1-X^2)a_\delta}\right]
    +(r_0+\delta X)^2d\Omega^2.
$$
在内紧集上，相关分母一致远离零，$a_\delta$ 及其高阶导数趋于常函数一的相应导数，且 $r_0+\delta X\to1/\sqrt\Lambda$，故得到 (35.2)。式中二维部分是标准去掉尺度后的 de Sitter 静态度规，球面半径保持不随 $X$ 变化。$\square$

这是随参数选择不同坐标的极限，不是把 $M=M_e$ 代回原静态图就直接出现一个开放的 $F>0$ 区间。关于这种近双根缩放的原始研究及后续推广，可参见 [Ginsparg 与 Perry](https://doi.org/10.1016/0550-3213(83)90636-3) 和 [Dias 与 Lemos](https://arxiv.org/abs/hep-th/0306194)。

## 35.2　把距离积分做到两端，再取极限

**命题 35.2（两视界的静态径向距离不趋零）。** 固定任一静态切片和球面方向，沿其径向从 $r_b$ 到 $r_c$ 的固有长度满足
$$
 L_\delta=\int_{r_b}^{r_c}\frac{dr}{\sqrt{F(r)}}
   =\frac1{\sqrt\Lambda}\int_{-1}^1
        \frac{dX}{\sqrt{(1-X^2)a_\delta(X)}}
   \ \longrightarrow\ \frac{\pi}{\sqrt\Lambda}.
 \tag{35.3}
$$

**证明。** 以 (35.1) 和 $dr=\delta\,dX$ 换元，得到中间的等式。靠近双根时 $a_\delta$ 在闭区间一致趋于一，且例如最终不低于 $1/2$。所以被积函数由常数乘 $(1-X^2)^{-1/2}$ 控制，这个上界在两端都可积。支配收敛给出右边，并用 $X=\sin\theta$ 算出积分为 $\pi$。$\square$

把 $X=\cos\theta$ 代进极限度规的静态径向部分，得到恰好 $\Lambda^{-1}d\theta^2$，从 $X=-1$ 到 $X=1$ 对应长度为 $\pi$ 的角区间。这也给了一个几何校验。这里说的是这一族静态切片的径向固有距离，不是给任意切片之间的一条坐标差赋予不依赖切片的意义。

## 35.3　原时间的零表面重力，与新时间的非零值不冲突

从 $F=\Lambda\delta^2(1-X^2)a_\delta(X)$ 可直接在两端对 $r$ 求导。按原时间 $\partial_t$ 比较，表面重力为
$$
 \kappa_{b,c}^{(t)}=\Lambda\delta\, a_\delta(\mp1),
$$
两边同时趋零。但 $\partial_T=(\Lambda\delta)^{-1}\partial_t$，所以改用放大后的无量纲时间，得到 $\kappa_{b,c}^{(T)}=a_\delta(\mp1)\to1$。这两个陈述来源于同一个度规，差别只是比较所用的时间尺度随参数退化了。

若改用中点 $X=0$ 的静止钟归一，Killing 向量应除以 $\sqrt{F(r_0)}=\sqrt\Lambda\,\delta$，因为 $a_\delta(0)=1$。这时两条表面重力趋于 $\sqrt\Lambda$，具有逆长度量纲。问“在极限中表面重力是多少”前，须先明确采用的是哪一族时钟归一。

## 习题

<div data-mb-exercise="ch35-ex01">

**35.1　离临界质量多近，根距才缩掉一半。** 用三根的乘积求 $M$ 与 $r_0,\delta$ 的精确关系，再推出 $M_e-M\sim(\sqrt\Lambda/2)\delta^2$。

</div>

<div data-mb-exercise="ch35-ex02">

**35.2　距离从哪一边逼近极限。** 写 $u=\delta/r_0$，将 $a_\delta^{-1/2}=\sqrt{(1+uX)/(1+uX/3)}$ 展到二次项，并用奇偶性求 $L_\delta$ 在 (35.3) 极限下的首个修正。

</div>

<div data-mb-exercise="ch35-ex03">

**35.3　为何只缩半径还不够。** 若用 $X=(r-r_0)/\delta$，但将新时间一般写为 $\widetilde T=C\delta^p t$（$C>0$ 不随 $\delta$ 变），证明要在内部得到有限非零的时间度规系数，必须取 $p=1$。

</div>

<div data-mb-exercise="ch35-ex04">

**35.4　固定点钟归一后的两个斜率。** 直接在 $X=\pm1$ 对 $F$ 求导，再用中点静止钟做共同归一，验证两边的极限值。

</div>

<div data-mb-exercise="ch35-ex05">

**35.5　乘积的两个因子曲率核对。** 对二维度规 $-f\,dT^2+f^{-1}dX^2$，用 Christoffel 符号检查标量曲率是 $-f''$；置 $f=1-X^2$，再连同外部尺度因子核对 (35.2) 两个因子的 Ricci 张量。

</div>

[查看习题解答](SOLUTIONS.md#第三十五章)
