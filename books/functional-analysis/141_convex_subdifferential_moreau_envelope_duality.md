# 第一百四十一章 凸次微分的极大单调性、Moreau 包络与 Fenchel 对偶近端

前两章从一般极大单调关系研究预解和 Yosida 正则化。凸函数的次微分是极大单调理论的重要实例，可用于非光滑函数及扩展实值约束，并将隐式预解解释成一个强凸优化问题。本章从凸分析的定义出发证明次微分的极大单调性，再建立 Moreau 包络的可微性和原始、对偶近端的分解恒等式。

## 141.1 仿射下界与近端问题的适定性

设 $H$ 为实 Hilbert 空间，$f:H\to(-\infty,+\infty]$ 为正常（proper，不恒为 $+\infty$ 且从不取 $-\infty$）、凸、范数下半连续函数。其有效定义域为 $\operatorname{dom}f=\{x:f(x)<+\infty\}$；次微分定义为
$$
\partial f(x)=\{a\in H:f(y)\ge f(x)+\langle a,y-x\rangle\text{ 对所有 }y\in H\},
$$
在有效定义域之外约定次微分为空集。将两个次梯度不等式相加可知，$\partial f$ 单调。

先证明 $f$ 存在连续仿射下界。取 $x_0\in\operatorname{dom}f$，点 $z_0=(x_0,f(x_0)-1)$ 不在非空闭凸上图集 $\operatorname{epi}f=\{(x,t):t\ge f(x)\}$ 中。令 $w=P_{\operatorname{epi}f}z_0$，并取分离向量 $(a,b)=z_0-w$、$c=\langle z_0-w,w\rangle_{H\times\mathbb R}$。由度量投影的变分不等式，任意 $(x,t)$ 在上图集时有 $\langle z_0-w,(x,t)-w\rangle_{H\times\mathbb R}\le0$，且 $\langle z_0-w,z_0\rangle_{H\times\mathbb R}-c=\|z_0-w\|_{H\times\mathbb R}^2>0$，故
$$
\langle a,x\rangle+bt\le c<\langle a,x_0\rangle+b(f(x_0)-1)
\quad ((x,t)\in\operatorname{epi} f).
$$
由于上图集包含沿 $t$ 轴正向的整条射线，必有 $b\le0$；若 $b=0$，代入上图集中的 $(x_0,f(x_0))$ 就与严格分离条件矛盾，故 $b<0$。任取有效定义域中的 $x$ 令 $t=f(x)$，两端同除以负数 $b$ 得
$$
f(x)\ge (c-\langle a,x\rangle)/b,
$$
对有效定义域之外的 $x$，上述仿射下界也成立。

给定 $\lambda>0,u\in H$，考察强凸目标
$$
F_u(y)=f(y)+\frac1{2\lambda}\|y-u\|^2.
$$
由仿射下界存在 $d\in H,c_0\in\mathbb R$ 使 $f(y)\ge\langle d,y\rangle+c_0$，因此 $F_u(y)\ge-\|d\|\|y\|+c_0+(\|y\|-\|u\|)^2/(2\lambda)$，该下界随 $\|y\|\to\infty$ 趋于正无穷，且有有限下界。因 $f$ 在某点有限，$\inf F_u\in\mathbb R$。取有限目标值的极小化序列，它由强制性有界，故有弱收敛子列。凸范数下半连续函数的上图集闭凸，由 Hahn–Banach 分离定理为弱闭集，故函数弱下半连续；这里亦可直接用于 $F_u$ 的闭凸上图集。因此其弱极限达到下确界，属于有效定义域。若有两个不同极小点，$f$ 的凸性及平方距离的严格凸性将使其中点的目标值严格小于极小值，矛盾。由此定义近端映射
$$
P_\lambda u=\operatorname{prox}_{\lambda f}(u)
=\arg\min_y\left(f(y)+\frac1{2\lambda}\|y-u\|^2\right).
$$

## 141.2 次梯度最优性条件与极大单调性

若 $p=P_\lambda u$，取任意 $y\in\operatorname{dom}f$ 及 $0<t\le1$，考察沿线段的比较点 $p_t=p+t(y-p)$：
$$
0\le F_u(p_t)-F_u(p)
\le t(f(y)-f(p))+\frac t\lambda\langle p-u,y-p\rangle
+\frac{t^2}{2\lambda}\|y-p\|^2 .
$$
除以 $t$ 并令 $t\downarrow0$，得 $(u-p)/\lambda\in\partial f(p)$。反之，若该次梯度关系成立，由次梯度不等式及平方距离展开得
$$
F_u(y)-F_u(p)\ge
\langle(u-p)/\lambda,y-p\rangle
+\lambda^{-1}\langle p-u,y-p\rangle+\frac1{2\lambda}\|y-p\|^2
=\frac1{2\lambda}\|y-p\|^2.
$$
所以 $p$ 是唯一最小点。两方向合并得
$$
\boxed{p=P_\lambda u\quad\Longleftrightarrow\quad
(u-p)/\lambda\in\partial f(p).}
$$
于是对任意 $u$，上述极小点 $p$ 满足 $u\in p+\lambda\partial f(p)$，因而 $I+\lambda\partial f$ 满射。由第139章的 Minty 定理，$\partial f$ 极大单调，且
$$
P_\lambda=(I+\lambda\partial f)^{-1}.
$$
由前章得近端的坚定非扩张性，以及 $A_\lambda=(I-P_\lambda)/\lambda$ 的 $1/\lambda$-Lipschitz 界。此外， $P_\lambda x=x$ 当且仅当 $0\in\partial f(x)$，由次微分定义，这等价于 $x$ 为全局极小点。

## 141.3 Moreau 包络及其梯度

定义有限值函数
$$
f_\lambda(u)=\inf_y\left(f(y)+\tfrac1{2\lambda}\|y-u\|^2\right)
=f(P_\lambda u)+\tfrac1{2\lambda}\|P_\lambda u-u\|^2.
$$
由仿射下界及有效定义域中任一点的比较估计，包络在全空间取有限实值，并且为凸函数：给定 $u,v$ 及 $\theta\in[0,1]$，在 $\theta u+(1-\theta)v$ 处以 $\theta P_\lambda u+(1-\theta)P_\lambda v$ 作为比较点，由 $f$ 和平方范数凸性可得包络的凸性不等式。

令 $p=P_\lambda u,q=P_\lambda(u+h)$，$a=(u-p)/\lambda,b=(u+h-q)/\lambda$。在 $u+h$ 处取 $p$ 为比较点，
$$
f_\lambda(u+h)-f_\lambda(u)\le\langle a,h\rangle+\frac{\|h\|^2}{2\lambda}.
$$
反之，在 $u$ 处取 $q$ 为比较点，
$$
f_\lambda(u+h)-f_\lambda(u)\ge\langle b,h\rangle-\frac{\|h\|^2}{2\lambda}.
$$
由 Yosida 近似的单调性，有 $\langle b-a,h\rangle\ge0$。结合前两式得 $-\|h\|^2/(2\lambda)\le f_\lambda(u+h)-f_\lambda(u)-\langle a,h\rangle\le\|h\|^2/(2\lambda)$。这里下界也可仅用 Lipschitz 性 $\|b-a\|\le\|h\|/\lambda$ 得到较弱的 $-3\|h\|^2/(2\lambda)$。上述双侧误差界为 $o(\|h\|)$，故包络 Fréchet 可微，且其导数在 Hilbert 空间中的 Riesz 表示为
$$
\boxed{\nabla f_\lambda(u)=\lambda^{-1}(u-P_\lambda u).}
$$
梯度是全空间定义的、$1/\lambda$-Lipschitz 的单值映射；原函数无须可微，其 Moreau 包络仍为 Fréchet 可微函数。并且 $\nabla f_\lambda$ 还满足第140章的 $\lambda$-余强制不等式。

## 141.4 Fenchel 共轭与 Moreau 恒等式

对正常、凸且下半连续函数 $f$，定义 Fenchel 共轭
$$
f^*(a)=\sup_{x\in H}(\langle a,x\rangle-f(x)).
$$
它是连续仿射函数上确界，因而凸且下半连续。由 141.1 的仿射下界，至少某个 $a$ 处上确界有限；与某个 $x$ 有效的比较又保证从不取 $-\infty$，故它也正常。由定义直接有 Fenchel 不等式 $f(x)+f^*(a)\ge\langle x,a\rangle$，其等号成立当且仅当 $a\in\partial f(x)$：这正表示 $\langle a,y\rangle-f(y)$ 在 $x$ 取得上确界。如果等号成立，则任意 $b$ 有
$$
f^*(b)\ge\langle b,x\rangle-f(x)
=f^*(a)+\langle x,b-a\rangle,
$$
故 $x\in\partial f^*(a)$。

现在令 $p=\operatorname{prox}_{\lambda f}(u)$、$a=(u-p)/\lambda$，从而 $a\in\partial f(p)$ 而 $p\in\partial f^*(a)$。由近端最优性条件，
$$
\frac{u/\lambda-a}{1/\lambda}=u-\lambda a=p\in\partial f^*(a)
\quad\Longrightarrow\quad
a=\operatorname{prox}_{(1/\lambda)f^*}(u/\lambda).
$$
因此得到 Moreau 原始–对偶分解：
$$
\boxed{
\operatorname{prox}_{\lambda f}(u)
+\lambda\operatorname{prox}_{(1/\lambda)f^*}(u/\lambda)=u .
}
$$
对偶近端参数为 $1/\lambda$，输入为 $u/\lambda$，将原函数替换为 $f^*$ 时必须同时调整参数和输入。

例如，取实直线上的 $f(x)=|x|$。对于 $|a|\le1$，$ax-|x|\le0$ 且 $x=0$ 取等号；对于 $|a|>1$，沿 $x$ 与 $a$ 同号的方向令 $|x|\to\infty$，上确界为 $+\infty$。故共轭 $f^*$ 为区间 $[-1,1]$ 的示性函数（在区间内取零，区间外取 $+\infty$）。对偶近端为到该区间的度量投影，Moreau 恒等式得 $P_\lambda u=u-\lambda P_{[-1,1]}(u/\lambda)=\operatorname{sgn}(u)(|u|-\lambda)_+$。代入包络公式，当 $|u|\le\lambda$，有 $P_\lambda u=0$ 及 $f_\lambda(u)=u^2/(2\lambda)$；当 $|u|>\lambda$，有 $|P_\lambda u|=|u|-\lambda$、$|P_\lambda u-u|=\lambda$，故 $f_\lambda(u)=|u|-\lambda/2$。包络的导数在内区间为 $u/\lambda$、在外区间为 $\operatorname{sgn}(u)$，连接点的左右导数均相等。

![绝对值的 Moreau 包络、近端映射与包络梯度](assets/ch141-moreau-absolute-value.svg)

图141.1　参数取1时，绝对值函数的 Moreau 包络（左）与相应近端映射及包络梯度（右）。虚竖线为两连接点，右图二者在每个输入处的和等于该输入。

## 习题

<div data-mb-exercise="ch141-ex01">

由闭凸上图集严格分离建立连续仿射下界，并证明近端问题极小点存在且唯一。

</div>
<div data-mb-exercise="ch141-ex02">

证明近端最小化与次梯度包含的等价，用 Minty 满射推出 $\partial f$ 极大单调。

</div>
<div data-mb-exercise="ch141-ex03">

证明 Moreau 包络凸、Fréchet 可微，且其梯度为 Yosida 映射。

</div>
<div data-mb-exercise="ch141-ex04">

由共轭定义证明 Fenchel 等号判据，并导出具有相应尺度参数的 Moreau 分解。

</div>
<div data-mb-exercise="ch141-ex05">

计算标量绝对值函数的共轭、近端与包络，证明包络梯度在连接点 $u=\pm\lambda$ 的连续性。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十一章)
