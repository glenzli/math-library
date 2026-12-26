# 第二章　射影直线的二次类为何来自重叠处

射影直线可以由两份仿射直线黏合而成。每份仿射图上的正则一形式都能逐项求出原函数，重叠处却有上一章遇到的 $dt/t$。它延伸不到任何一整张图上，因而不能直接作为全局一形式。若把它看作两张图之间的一份黏合数据，它就出现在 Čech 次数一、微分形式次数一的位置。要判定它是否被某个边界消去，需要同时跟踪限制截面的差与取微分的符号。

## 2.1 两张图上的复形

设 $k$ 是域，$X=\mathbf P^1_k$ 的齐次坐标记为 $[X_0:X_1]$。以 $U_0=D_+(X_0)$ 和 $U_\infty=D_+(X_1)$ 覆盖 $X$，并写 $W=U_0\cap U_\infty$。这两个标准开集及其交为

$$
U_0=\operatorname{Spec} k[t],\quad t=X_1/X_0,
\qquad U_\infty=\operatorname{Spec} k[s],\quad s=X_0/X_1,
\qquad W=\operatorname{Spec} k[t,t^{-1}],\quad s=t^{-1}.
$$

第二张图上的 $ds$ 限制到重叠处时等于 $-t^{-2}dt$，这是第一章的分式导数公式。两张图上的一形式各自由 $dt$ 或 $ds$ 生成，故 $X$ 上的 $\Omega^q_{X/k}$ 在 $q\ge 2$ 时为零。

**外部输入定理 2.1（Čech 计算超上同调）。** 在环化空间 $(X,\mathcal R)$ 上，设 $\mathcal F^\bullet$ 是有下界的 $\mathcal R$-模层复形，$\mathcal U$ 是有限有序开覆盖。若对 $\mathcal U$ 每个非空有限交 $V$ 和每一项 $\mathcal F^q$ 都有 $H^i(V,\mathcal F^q)=0$（$i>0$），则交替 Čech 双复形的总复形计算 $\mathbb H^\bullet(X,\mathcal F^\bullet)$。这里调用逐项无环覆盖上的 Čech 超上同调比较，以及有序覆盖上全指标 Čech 复形与交替版本的比较。两者的同调代数证明由所引文献提供。 [Stacks Project，引理 20.25.2（0FLH）](https://stacks.math.columbia.edu/tag/0FLH) · [引理 20.23.6（01FM）](https://stacks.math.columbia.edu/tag/01FM)

本章把 $\Omega^\bullet_{X/k}$ 看作常值系数层 $\underline k$ 的模层复形，其各项又分别是准凝聚 $\mathcal O_X$-模。$U_0,U_\infty,W$ 都仿射，所以每一项在这三个开集上都没有高阶层上同调。这里用到的仿射消失定理适用于每一层，故无需把微分看成 $\mathcal O_X$-线性映射。 [Stacks Project，引理 30.2.2（01XB）](https://stacks.math.columbia.edu/tag/01XB)

**定义 2.2（两图的总复形）。** 设 $C^{p,q}$ 中 $p$ 为 Čech 次数，$q$ 为微分形式次数。按 $U_0,U_\infty$ 排序，交替 Čech 双复形在每个 $q$ 有

$$
C^{0,q}=\Omega^q(U_0)\oplus\Omega^q(U_\infty),\qquad
C^{1,q}=\Omega^q(W),\qquad C^{p,q}=0\quad(p\ge 2).
$$

此处 $\Omega^q(V)=\Gamma(V,\Omega^q_{X/k})$。对一对截面取 $\delta(a,b)=b|_W-a|_W$，并且在 Čech 次数一时取 $\delta=0$。总次数为 $p+q$，总微分在 $C^{p,q}$ 中定义为 $D=\delta+(-1)^p d$。因为 $d$ 和限制交换，所以 $\delta d=d\delta$。对 $D^2$ 里的混合项，从同一个 $C^{p,q}$ 得到 $(-1)^p\delta d+(-1)^{p+1}d\delta=0$，而 $\delta^2=d^2=0$，故 $D^2=0$。

## 2.2 计算各次上同调

为便于分清项的来源，在总次数一把元素写成 $(\omega_0,\omega_\infty,h)$，其中 $\omega_0,\omega_\infty$ 来自两张图的一形式，$h$ 是重叠处的函数。若 $f\in k[t]$、$g\in k[s]$，两条总微分便是

$$
\begin{aligned}
D^0(f,g)&=(df,dg,\delta(f,g)),\qquad \delta(f,g)=g(t^{-1})-f(t),\\
D^1(\omega_0,\omega_\infty,h)&=\delta(\omega_0,\omega_\infty)-dh,\\
\delta(f(t)dt,g(s)ds)&=\big(-t^{-2}g(t^{-1})-f(t)\big)dt.
\end{aligned}
$$

最后一式表明，两张图的一形式分别覆盖了重叠处 Laurent 一形式的非负指数和至多 $-2$ 的指数。两组指数之间正好空出 $-1$。

**定理 2.3（射影直线的代数 de Rham 上同调）。** 设 $k$ 特征为零。则

$$
H^0_{\mathrm{dR}}(\mathbf P^1_k/k)=k,\qquad
H^1_{\mathrm{dR}}(\mathbf P^1_k/k)=0,\qquad
H^2_{\mathrm{dR}}(\mathbf P^1_k/k)=k\cdot[dt/t],
$$

更高次皆为零。这里 $[dt/t]$ 由 $C^{1,1}=\Omega^1(W)$ 中的一形式 $t^{-1}dt$ 代表，方括号记其总上同调类。

**证明。** 定理 2.1 适用，所以计算定义 2.2 的总复形即可。

在总次数零，$D^0(f,g)=0$ 蕴含 $df=dg=0$。按幂比较系数可知 $f,g$ 为常数，且 $\delta(f,g)=0$ 要求这两个常数相同。

在总次数一，设 $D^1(\omega_0,\omega_\infty,h)=0$。每张图是仿射直线，由第一章定理 1.6 的无穿孔情形可取 $f\in k[t]$、$g\in k[s]$，满足 $df=\omega_0$、$dg=\omega_\infty$。减去 $D^0(f,g)$ 后，只剩 $(0,0,h-\delta(f,g))$。它仍为上闭链，所以 $d(h-\delta(f,g))=0$。在 $W$ 的 Laurent 环中，特征零保证导数的核仍为 $k$，故 $h-\delta(f,g)$ 为常数 $c$。再减去 $D^0(0,c)=(0,0,c)$，剩下零。这证明所有总次数一的上闭链都是边界。

总次数二只有 $k[t,t^{-1}]dt$，其元素自动为上闭链。由上面的限制公式，$\delta$ 在一形式上的像恰为

$$
\big(k[t]+t^{-2}k[t^{-1}]\big)dt.
$$

另一方面，任一 Laurent 幂的微分为 $d(t^m)=m t^{m-1}dt$（$m\in\mathbb Z$）。能产生 $t^{-1}dt$ 的唯一候选是 $m=0$，但此时系数为零。故 $dh$ 落在同一个子空间中，$D^1$ 的像就是该子空间。商空间的一组基是 $[dt/t]$，其系数由重叠处一形式在 $t=0$ 的留数读出。总次数三及以上的项为零，因为 $p,q$ 都至多为一。 $\square$

两张图上能够黏合的全局一形式为零。按限制公式，在重叠处来自 $U_0$ 的指数非负，而来自 $U_\infty$ 的指数至多为 $-2$，两者相等就都为零。可见若只对 $X$ 的全局形式取上同调，便会漏掉总次数二的类。把 $dt/t$ 也写成 $d\log t$ 时，这个符号表示单位 $t$ 的微分除以 $t$，计算只用代数运算。在 $s=t^{-1}$ 坐标下，$ds/s=-dt/t$。若同时交换两张图的顺序，Čech 次数一还会出现一个负号，因而同一总上同调类可由交换后的 $ds/s$ 表示。

## 习题

本节各题均设 $k$ 的特征为零，并沿用两张标准图的坐标。

<div data-mb-exercise="adr-form-difference">

**习题 2.1。** 计算 $\delta((t^2+1)dt,(2s^2-s+3)ds)$。用同样的比较方法证明 $\Gamma(\mathbf P^1_k,\Omega^1_{X/k})=0$。

</div>

<div data-mb-exercise="adr-degree-one-boundary">

**习题 2.2。** 设 $(\omega_0,\omega_\infty,h)=(2t\,dt,3s^2\,ds,t^{-3}-t^2+4)$。先验证它是总次数一的上闭链，再写出一对函数 $(f,g)$，使它等于 $D^0(f,g)$。

</div>

<div data-mb-exercise="adr-representative-reduction">

**习题 2.3。** 求 $(3t^2+2t^{-1}-4t^{-3})dt\in C^{1,1}$ 的总上同调类。显式写出这份一形式与所求标准代表元之差为某个 $D^1(\omega_0,\omega_\infty,h)$。

</div>

<div data-mb-exercise="adr-reordered-cech">

**习题 2.4。** 把开覆盖的顺序改为 $(U_\infty,U_0)$。证明交换 Čech 次数零的两项、在 Čech 次数一乘以 $-1$，给出新旧总复形的同构。在新顺序下写出原生成元的代表，并用 $s$ 表示它。

</div>

<div data-mb-exercise="adr-projective-power-pullback">

**习题 2.5。** 对正整数 $m$，考虑幂态射 $[X_0:X_1]\mapsto[X_0^m:X_1^m]$。用两张图上的相容环映射说明这个态射及其在总复形上的拉回是良定义的，并求它在 $H^2_{\mathrm{dR}}(\mathbf P^1_k/k)$ 上的作用。

</div>
