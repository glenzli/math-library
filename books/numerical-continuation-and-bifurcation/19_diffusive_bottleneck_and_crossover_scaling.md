# 第十九章　噪声穿过二次瓶颈时，转速为何出现三分之一次方

确定性相位刚走出锁频边缘时，最慢一段受漂移的二次零点控制，所以通过时间服从平方根量级。现在让扩散不再为零，并同时把系统靠近那个零点。整圈概率通量的积分式仍精确，但只有瓶颈附近的两项坐标需要缩放。这样可以得到一条在锁频边缘两侧都适用的过渡函数。

## 19.1 漂移偏置与噪声怎样同阶

沿用上一章的模型，令 $b(x)=\delta+g(x)$，其中 $g$ 为 $L$ 周期的光滑非负函数，一圈只有一个零点，坐标取在 $x=0$；且
$$
g(x)=\alpha x^2+O(|x|^3),\qquad \alpha>0 .
$$
在（18.2）中，通量分母可写作
$$
Z_D=\int_{-L/2}^{L/2}\int_0^L
    \exp\!\left[-\frac1D\int_0^s(\delta+g(x+v))\,dv\right]\,ds\,dx .
\tag{19.1}
$$
若 $x,s$ 都是 $\ell$ 的量级，指数中的二次漂移部分是 $\alpha\ell^3/D$。令 $\ell=(D/\alpha)^{1/3}$ 后，该量为一；偏置则应取 $\delta=\alpha^{1/3}D^{2/3}a$，使 $\delta\ell/D=a$。这里的 $a$ 为固定实数，允许偏置略为负。$D$ 足够小时整圈漂移积分仍为正，因为 $g$ 的积分为正且 $\delta\to0$。

## 19.2 把整圈积分收缩到瓶颈

**定理 19.1（二次瓶颈的扩散过渡）。** 在上述假设及缩放下，定义
$$
\mathcal I(a)=\sqrt{\pi}\int_0^\infty u^{-1/2}e^{-a u-u^3/12}\,du .
$$
当 $D\downarrow0$，有
$$
\frac{Z_D}{(D/\alpha)^{2/3}}\longrightarrow\mathcal I(a),\qquad
\frac{J(D)}{\alpha^{2/3}D^{1/3}}\longrightarrow\frac1{\mathcal I(a)} .
\tag{19.2}
$$

**证明。** 选足够小的 $\eta>0$，使 $|x|\le2\eta$ 时 $g(x)\ge(\alpha/2)x^2$，并且这整个区间没有跨越周期坐标的切缝。在（19.1）中，若 $s\ge\eta/2$，从 $x$ 出发对 $g$ 积分至少包含固定长度 $\eta/2$。该积分关于 $x$ 连续且处处为正，故有一致的正下界；$\delta s$ 的负项会趋零，整块只给指数小量。若 $0\le s<\eta/2$ 且 $|x|>\eta$，整个积分路径离零点至少 $\eta/2$（按圆周距离），故 $g$ 沿途有一致的正下界；对 $s$ 积分只给 $O(D)$，也比 $\ell^2$ 小。

剩下 $|x|\le\eta,\ 0\le s<\eta/2$。代入 $x=\ell z,\ s=\ell u$，面积因子为 $\ell^2$。指数中的积分逐点趋于 $au+\int_0^u(z+v)^2dv$。在展开后的区域上，其被积项至多为
$$
\exp\!\left(|a|u-\tfrac12\int_0^u(z+v)^2dv\right),
$$
区域外取零。完成平方得
$$
\int_0^u (z+v)^2\,dv=u(z+u/2)^2+u^3/12.
\tag{19.3}
$$
所以支配函数关于 $z$ 的积分为 $\sqrt{2\pi/u}\exp(|a|u-u^3/24)$，在 $u>0$ 可积。由控制收敛，极限的实际 $z$ 积分为 $\sqrt{\pi/u}$ 乘 $\exp(-au-u^3/12)$。这给出第一个极限。最后 $A_D=D^{-1}\int_0^L(\delta+g(x))\,dx\to+\infty$，将（18.2）的分子 $D(1-e^{-A_D})$ 除以得出的分母极限，即得通量尺度。

## 19.3 两侧如何接上确定性和势垒

在 $a=0$，通量的主量级是 $\alpha^{2/3}D^{1/3}$，与无噪声在精确零漂移瓶颈处不走动的结论不同。小而固定的负 $a$ 仍给正通量：有局部逆漂移的一小段，但一整圈的方向并未反转。若在已得的缩放函数中令 $a\to+\infty$，代入 $v=au$ 得 $\mathcal I(a)\sim\pi/\sqrt a$。此时通量的尺度表达式接上 $\sqrt{\alpha\delta}/\pi$，正是确定性二次瓶颈的通过律。这里是先取固定 $a$ 的噪声缩放极限，再分析过渡函数的大 $a$ 渐近；没有声称能对随 $D$ 任意发散的 $a$ 直接互换这两个极限。

## 习题

<div data-mb-exercise="ch19-ex01">

**习题 19.1。** 若 $g(x)=1-\cos x$、$L=2\pi$，找出 $\alpha$ 和与 $D$ 同阶比较所需的偏置 $\delta$。对 $\delta=0$ 写出通量和展开平均速度的主项。

</div>

<div data-mb-exercise="ch19-ex02">

**习题 19.2。** 核对（19.3），并证明 $\mathcal I(a)>0$ 且严格随 $a$ 下降。由此说明式（19.2）的极限净转速尺度如何随偏置变化。

</div>

<div data-mb-exercise="ch19-ex03">

**习题 19.3。** 将 $\mathcal I(0)$ 写成 Gamma 函数的一个取值，给出全部常数。

</div>

<div data-mb-exercise="ch19-ex04">

**习题 19.4。** 证明 $\mathcal I(a)\sim\pi/\sqrt a$（$a\to+\infty$），并核对把 $\delta=\alpha^{1/3}D^{2/3}a$ 代回后怎样得到确定性平方根律的常数。

</div>

<div data-mb-exercise="ch19-ex05">

**习题 19.5。** 对 $A\to+\infty$ 考察 $\mathcal I(-A)$。用 $u=\sqrt A\,v$ 找出指数的唯一最大点，并用 Laplace 法求 $\mathcal I(-A)$ 的主项，包括前因子。这个极限描述的是过渡函数的哪一侧？

</div>

[本章习题解答](SOLUTIONS.md#第十九章)
