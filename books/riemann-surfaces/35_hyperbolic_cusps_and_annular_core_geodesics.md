# 第三十五章　缩小圆环的内圈，什么时候短闭曲线变成双曲尖点

穿过一个圆环，在欧氏图上也许只要走很短的距离；换成完备双曲度量，两端却都在无穷远。有限模数的环上有一条最短的绕圈路线。让内圈向零缩，这条线不只变短，还会向里退到任何固定的紧区域之外。极限的穿孔圆盘保留了绕圈的同伦类，但不再有闭测地线代表它。

**先修。** [圆环的共形模数](16_annulus_modulus_and_neck_energy.md)与[上半平面 Poincaré 度量](34_poincare_metric_and_schwarz_pick_on_quotients.md)。

## 35.1　把水平平移的商画成一个穿孔

令 $q=e^{2\pi i w}$，把 $\mathbb H$ 除以 $w\mapsto w+1$，得到穿孔圆盘 $0<|q|<1$。由 $|dq|=2\pi |q|\,|dw|$ 和 $\log(1/|q|)=2\pi\operatorname{Im}w$，

$$
ds_*=\frac{|dq|}{|q|\log(1/|q|)}=\frac{\sqrt{dt^2+d\theta^2}}{t},\qquad
t=\log(1/|q|),\quad \theta\in\mathbb R/2\pi\mathbb Z. \tag{35.1}
$$

从 $t=t_0>0$ 沿径向走到 $t=T$，长度是 $|\log(T/t_0)|$；其他连法也不可能在径向变化上花得更少，因为长度元至少为 $|dt|/t$。向穿孔处 $T\to\infty$，距离趋于无穷。但 $t=T$ 的整圈周长只有 $2\pi/T$，而它里面 $t>T$ 的双曲面积为

$$
\int_T^\infty \int_0^{2\pi}\frac{d\theta\,dt}{t^2}=\frac{2\pi}{T}.
$$

所以尖点能同时**无限深**而**尾部面积有限**，两种测量没有冲突。要注意：靠 $|q|=1$ 的另一端并非这个尖点。

这个商里不存在绕穿孔的闭测地线。若有一条，其提升会在非零平移下作为整条上半平面测地线保持不变。正平移只有一个边界固定点 $\infty$，且其任何非零整数次幂也一样；因此不可能保持一个由两个不同端点组成的无序对（即便交换端点，平方也必须逐一固定）。另一方面，$t=T$ 的圆周可任意短，说明绕圈类的长度下确界为零但取不到。

## 35.2　有限圆环里，两侧必须共享一条最短绕行线

取 $A_\rho=\{\rho<|q|<1\}$，$L=\log(1/\rho)>0$。万能覆盖是带状域 $0<\operatorname{Im}w<L$，$q=e^{iw}$，甲板平移步长为 $2\pi$。映射 $u=e^{\pi w/L}$ 将该带双全纯地送到 $\mathbb H$，其辐角在 $(0,\pi)$ 内。把 $\mathbb H$ 的尺拉回来：

$$
ds_L=\lambda_L(t)\sqrt{dt^2+d\theta^2},\qquad
\lambda_L(t)=\frac{\pi}{L\sin(\pi t/L)},\qquad 0<t<L. \tag{35.2}
$$

这里 $t=\operatorname{Im}w=\log(1/|q|)$；因此 (35.2) 在 $t\downarrow0$ 与 $t\uparrow L$ 两端分别像 $1/t$ 与 $1/(L-t)$。两端都要无限长的径向路才能接近。相比 (35.1)，有限环的内端周长趋于无穷，不会在内端越缩越短。

**命题 35.1（核心测地线和模数）。** 任何绕数 $j\ne0$ 的闭分段光滑曲线，其双曲长度至少 $|j|\,2\pi^2/L$。且恰在沿 $t=L/2$ 同方向绕 $|j|$ 次时（忽略停顿和重参数化）达到该长度。特别地，原始核心闭测地线的长为

$$
\ell_{\rm core}=\frac{2\pi^2}{L}=\frac{\pi}{\operatorname{mod}(A_\rho)}.
$$

**证明。** 把 $\theta$ 沿曲线提升为实变量。$\lambda_L(t)\ge\pi/L$，等号只在 $t=L/2$，故

$$
\int\lambda_L(t)\sqrt{\dot t^{\,2}+\dot\theta^{\,2}}\,ds
\ge\frac{\pi}{L}\int|\dot\theta|\,ds
\ge\frac{\pi}{L}\,2\pi |j|.
$$

若达到等号，第一式要求径向速度为零，运动发生在 $L/2$，第二式要求角度不反向。反过来这条中圈给出等号。它真是测地线也可独立看出：带状域的中线 $t=L/2$ 在 $u=e^{\pi w/L}$ 下变成正虚轴，后者是 $\mathbb H$ 的测地线。$\square$

## 35.3　模数变大时，哪一部分看上去像尖点

让 $L\to\infty$。在任意固定紧区间 $0<a\le t\le b<\infty$，有

$$
\lambda_L(t)=\frac1t\frac{\pi t/L}{\sin(\pi t/L)}
\longrightarrow \frac1t
$$

且收敛一致，正好给出尖点尺。核心位于 $t=L/2$，从所有这样的固定区间里退出，其长度又按 $1/L$ 缩小；在极限中既没有剩下一条零长度测地线，也没有从尖点起一条有限路。

固定角度时，两条水平圈 $t=t_1,t_2$ 的距离是沿径向算出来的

$$
\left|\log\tan\frac{\pi t_2}{2L}-\log\tan\frac{\pi t_1}{2L}\right|.
$$

因为任何路径的长度至少为 $\int\lambda_L(t)|dt|$，常角径向路达到这个数。对固定的 $t_1,t_2>0$ 取极限，就是尖点尺上的 $|\log(t_2/t_1)|$。

## 习题

[查看本章题解](SOLUTIONS.md#第三十五章)

<div data-mb-exercise="ch35-ex01">

**练习 35.1。** 在穿孔圆盘中，求圈 $|q|=e^{-T}$ 的周长、其内侧面积以及它到 $|q|=e^{-2T}$ 的距离。比较 $T\to\infty$ 时三者。

</div>

<div data-mb-exercise="ch35-ex02">

**练习 35.2。** 在 $A_\rho$ 中，求 $\{a<t<b\}$（$0<a<b<L$）的面积。固定 $a$ 令 $b\uparrow L$ 时是否有限？与尖点尾部相比如何？

</div>

<div data-mb-exercise="ch35-ex03">

**练习 35.3。** 对 $\rho=e^{-2\pi}$，求核心的欧氏半径、双曲长度与绕两圈的最短长度，并用模数复核。

</div>

<div data-mb-exercise="ch35-ex04">

**练习 35.4。** 对固定 $0<a\le t\le b$，证明 $\lambda_L(t)-1/t=O(L^{-2})$ 一致成立，并求 $L^2(\lambda_L(t)-1/t)$ 的一致极限。

</div>

<div data-mb-exercise="ch35-ex05">

**练习 35.5。** 若把尖点定义中的平移换成 $w\mapsto w+c$，$c>0$，写出新的穿孔圆盘坐标，重新算下传度量。再解释为什么这个变化不产生核心闭测地线。

</div>
