# 第九章　走完近端一步，剩下的那一段去了哪里

把 $x=(3,-2)$ 投影到第一象限，得到 $(3,0)$。被留下的 $(0,-2)$ 不只是误差：它是 $x$ 在第三象限（含边界）上的投影。两个向量正交，加起来正好回到 $x$。如果把象限换成任意闭凸函数的近端映射，仍能得到这样的两段分解；只是另一段由共轭函数决定，也不一定正交。

## 9.1 使仿射下界贴住原函数

以下仍在实 Hilbert 空间 $H$ 中。第八章得到 $p=\operatorname{prox}_{\lambda f}(x)$ 时，向量 $q=(x-p)/\lambda$ 规定了穿过点 $(p,f(p))$ 的一条仿射下界。现在反过来，先给斜率 $q$，找能画得最高的仿射下界。

**定义 9.1（Fenchel 共轭）。** 对闭、适当凸函数 $f:H\to(-\infty,+\infty]$，定义
$$
f^*(q)=\sup_{z\in\operatorname{dom} f}\big(\langle q,z\rangle-f(z)\big).
$$
于是与 $q$ 平行的仿射下界 $\langle q,z\rangle-\beta$ 能落在 $f$ 下方，当且仅当 $\beta\ge f^*(q)$。若 $f^*(q)=+\infty$，就没有具有该斜率的有限仿射下界。

**引理 9.2（贴住时可以交换两边）。** 在定义 9.1 的条件下，$f^*$ 闭、适当且凸。对 $p\in\operatorname{dom}f$ 和 $q\in H$，有
$$
f(p)+f^*(q)\ge\langle p,q\rangle,
$$
取等当且仅当 $q\in\partial f(p)$。此时 $f^*(q)$ 有限，而且 $p\in\partial f^*(q)$。

**证明。** 共轭是非空族连续仿射函数的上确界，所以凸、下半连续且不取 $-\infty$。由命题 8.1，存在 $p_0$ 和 $q_0\in\partial f(p_0)$。次梯度不等式保证 $q_0$ 处的上确界由 $z=p_0$ 取到，值为 $\langle q_0,p_0\rangle-f(p_0)$，故 $f^*$ 适当。一般地，在上确界里取 $z=p$ 即得不等式；取等相当于
$$
\langle q,z\rangle-f(z)\le\langle q,p\rangle-f(p)
\quad(z\in\operatorname{dom}f),
$$
这就是 $q\in\partial f(p)$。在这种情形下，对任意 $r$ 有
$$
f^*(r)\ge\langle r,p\rangle-f(p)=f^*(q)+\langle p,r-q\rangle,
$$
说明 $p\in\partial f^*(q)$。这里不需要先证明双重共轭公式。

## 9.2 互补的近端点带着不同的步长

**定理 9.3（Moreau 的近端分解与包络分解）。** 若 $f:H\to(-\infty,+\infty]$ 闭、适当且凸，则对每个 $x\in H$ 和 $\lambda>0$，有
$$
\operatorname{prox}_{\lambda f}(x)+
\lambda\,\operatorname{prox}_{(1/\lambda)f^*}(x/\lambda)=x \tag{9.1}
$$
及
$$
f_\lambda(x)+(f^*)_{1/\lambda}(x/\lambda)=\frac{\|x\|^2}{2\lambda}. \tag{9.2}
$$
特别地，第八章的 $g_\lambda(x)$ 就是右侧共轭问题的近端点 $\operatorname{prox}_{(1/\lambda)f^*}(x/\lambda)$。

**证明。** 令 $p=\operatorname{prox}_{\lambda f}(x)$、$q=(x-p)/\lambda$。由命题 8.1 和引理 9.2 分别有 $q\in\partial f(p)$ 和 $p\in\partial f^*(q)$。由于
$$
\frac{x/\lambda-q}{1/\lambda}=p,
$$
再次用命题 8.1，得到 $q=\operatorname{prox}_{(1/\lambda)f^*}(x/\lambda)$，即（9.1）。在两个最小值中代入 $p,q$，得到
$$
\begin{aligned}
f_\lambda(x)&=f(p)+\frac{\lambda}{2}\|q\|^2,\\
(f^*)_{1/\lambda}(x/\lambda)&=f^*(q)+\frac{\|p\|^2}{2\lambda}.
\end{aligned}
$$
引理 9.2 给出 $f(p)+f^*(q)=\langle p,q\rangle$，两式相加便是 $\|p+\lambda q\|^2/(2\lambda)$，而 $p+\lambda q=x$。

注意第一项是输入 $x$、步长 $\lambda$；第二项则是输入 $x/\lambda$、步长 $1/\lambda$。在 $\lambda=1$ 时这两个区别都看不出来。当两边映射的计算难度明显不同时，式（9.1）允许选容易的一边算。

## 9.3 哪些时候真是正交分解

**定义 9.4（极锥与支持函数）。** 设 $K\subseteq H$ 非空，支持函数为 $\sigma_K(q)=\sup_{z\in K}\langle q,z\rangle$。记 $\iota_K$ 在 $K$ 内取 $0$，在外取 $+\infty$，则 $\sigma_K=\iota_K^*$，其中右边的上确界理解为定义 9.1 的表达式。对非空闭凸锥 $C$，定义负号约定下的极锥
$$
C^\circ=\{q\in H:\langle q,z\rangle\le0 \text{ 对所有 } z\in C\}.
$$
本文的锥对非负缩放封闭，因此包含 $0$。$C^\circ$ 是一族闭半空间的交，故非空、闭、凸且为锥。

**定理 9.5（极锥投影分解）。** 对非空闭凸锥 $C\subseteq H$ 和 $x\in H$，有
$$
x=P_Cx+P_{C^\circ}x,\qquad
\langle P_Cx,P_{C^\circ}x\rangle=0. \tag{9.3}
$$
反过来，若 $p\in C,\ r\in C^\circ,\ x=p+r,\ \langle p,r\rangle=0$，则 $p=P_Cx,\ r=P_{C^\circ}x$。特别地，$(C^\circ)^\circ=C$。

**证明。** 对 $q\in C^\circ$，支持函数 $\sigma_C(q)=0$，因为 $0\in C$。若 $q\notin C^\circ$，找到 $z\in C$ 使 $\langle q,z\rangle>0$，沿 $z$ 的非负倍数便使支持函数为 $+\infty$。故 $\iota_C^*=\iota_{C^\circ}$。任意步长下，对示性函数的近端映射就是到相应集合的投影。对 $f=\iota_C$、$\lambda=1$ 用（9.1）得到（9.3）的向量等式；因 $f(p)=f^*(q)=0$，引理 9.2 的取等式还给出 $\langle p,q\rangle=0$。

反过来，对于任意 $z\in C$，有 $\langle x-p,z-p\rangle=\langle r,z\rangle\le0$，由引理 4.1 得 $p=P_Cx$。对于任意 $s\in C^\circ$，有 $\langle x-r,s-r\rangle=\langle p,s\rangle\le0$，同理 $r=P_{C^\circ}x$。若 $x\in(C^\circ)^\circ$，用正向分解记 $x=p+r$，则 $\langle x,r\rangle=\|r\|^2\le0$，故 $r=0,\ x\in C$。反向包含由极锥定义直接得到。

闭凸锥不必是子空间，例如包含正半轴的锥不包含相反方向。一般闭凸集更没有沿着射线缩放的自由，不能把它与极锥直接凑成两块。

**命题 9.6（支持函数的近端映射）。** 若 $K\subseteq H$ 非空、闭且凸，则对 $\tau>0$ 及 $x\in H$，
$$
\operatorname{prox}_{\tau\sigma_K}(x)=x-\tau P_K(x/\tau). \tag{9.4}
$$
即使 $K$ 无界、$\sigma_K$ 在一部分点上为 $+\infty$，这个式子仍成立。

**证明。** 在（9.1）中取 $f=\iota_K,\ \lambda=1/\tau$，以 $x/\tau$ 为输入。此时第一项是 $P_K(x/\tau)$，第二项是 $(1/\tau)\operatorname{prox}_{\tau\sigma_K}(x)$。乘以 $\tau$ 并移项即得。

**例题 9.7（把投影到盒子变成软阈值）。** 在 $\mathbb R^n$ 内令 $K=[-1,1]^n$，求 $\operatorname{prox}_{\tau\|\cdot\|_1}$。

**解。** 对每个 $x\in\mathbb R^n$，逐坐标选 $z_i=\operatorname{sgn}(x_i)$ 达到 $\sup_{z\in K}\langle z,x\rangle=\sum_i|x_i|$。而平方距离到 $K$ 的投影逐坐标截到 $[-1,1]$。由（9.4），逐坐标减去 $\tau$ 倍的截断，得到
$$
\big(\operatorname{prox}_{\tau\|\cdot\|_1}(x)\big)_i
=\operatorname{sgn}(x_i)\max\{|x_i|-\tau,0\}.
$$
恰在 $|x_i|=\tau$ 时也输出零。这个公式中，落在阈值以内的一整个小区间都会被送到零，不是只把大坐标限制在一个固定范围内。

## 延伸阅读

近端分解与锥投影分解可参读 J. J. Moreau 的原文 [Proximité et dualité dans un espace hilbertien](https://numdam.org/articles/10.24033/bsmf.1625/)，*Bulletin de la Société Mathématique de France* 93 (1965), 273–299。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**9.1** 令 $f(t)=a t^2/2$，其中 $a>0$。直接配方求 $f^*$，独立算出原函数和共轭的两次最小化，验证一般 $\lambda>0$ 下的（9.1）和（9.2）。

</div>

<div data-mb-exercise="ch09-ex02">

**9.2** 在 $\mathbb R^2$ 令 $C=\{(s,t):t\ge |s|\}$。先求极锥，再将 $x=(2,0)$ 正交分解为落在两锥中的向量；验证范数平方相加。

</div>

<div data-mb-exercise="ch09-ex03">

**9.3** 在 $\mathbb R^3$ 取 $x=(-4,1,2)$、$\tau=2$、$f=\|\cdot\|_1$。用盒投影求近端点 $p$，并用次微分直接核对 $p$；计算 $f_\tau(x)$。

</div>

<div data-mb-exercise="ch09-ex04">

**9.4** 在 $\mathbb R^2$ 令 $f(x)=\|x\|_2$。把它写成支持函数并求 $\operatorname{prox}_{\tau f}$，再分别算 $x=(3,4)$ 在 $\tau=2$ 和 $\tau=6$ 时的近端点。

</div>

<div data-mb-exercise="ch09-ex05">

**9.5** 在 $\mathbb R$ 取 $K=[1,2]$。写出 $\sigma_K$ 的分段公式，用（9.4）求 $\operatorname{prox}_{\sigma_K}(x)$，并用一个具体的 $x$ 说明 $x=P_Kx+\operatorname{prox}_{\sigma_K}(x)$ 可以不正交。

</div>
