# 第一百四十一章 凸次微分的极大单调性、Moreau 包络与 Fenchel 对偶近端

前两章从一般极大单调关系研究预解和 Yosida 正则化。凸函数的次微分是这一理论最重要的实例：它允许非光滑函数和扩展值约束，并将隐式预解解释成一个强凸优化问题。本章从凸分析的最基本定义证明该次微分极大单调，再建立包络光滑性和原始、对偶近端的精确分解。

## 141.1 仿射下界与近端极小点存在

设 $H$ 为实 Hilbert 空间，$f:H\to(-\infty,+\infty]$ 为正常（不恒为 $+\infty$ 且从不取 $-\infty$）、凸、范数下半连续函数。其有效定义域为 $\operatorname{dom}f=\{x:f(x)<+\infty\}$；次微分定义为
$$
\partial f(x)=\{a\in H:f(y)\ge f(x)+\langle a,y-x\rangle\text{ 对所有 }y\in H\},
$$
定义域外约定为空。由两个次梯度不等式相加，$\partial f$ 单调。

首先证明 $f$ 存在连续仿射下界。取 $x_0\in\operatorname{dom}f$，点 $z_0=(x_0,f(x_0)-1)$ 不在非空闭凸上图集 $\operatorname{epi}f=\{(x,t):t\ge f(x)\}$。在 $H\times\mathbb R$ 中取其最近点，并以二者之差作为分离向量 $(a,b)$，最近点不等式给某常数 $c$ 使
$$
\langle a,x\rangle+bt\le c<\langle a,x_0\rangle+b(f(x_0)-1)
\quad ((x,t)\in\operatorname{epi} f).
$$
因上图集沿 $t$ 向上封闭，必有 $b\le0$；如果 $b=0$，代入上图集中的 $(x_0,f(x_0))$ 就与严格分离矛盾，故 $b<0$。对任一有效 $x$ 令 $t=f(x)$，除以负 $b$ 得
$$
f(x)\ge (c-\langle a,x\rangle)/b,
$$
对无效 $x$ 也自动成立。这就是仿射下界。

给定 $\lambda>0,u\in H$，考察强凸目标
$$
F_u(y)=f(y)+\frac1{2\lambda}\|y-u\|^2.
$$
仿射下界保证 $F_u$ 有有限下界且强制增长（$\|y\|\to\infty$ 时趋无穷）。取有界极小序列，Hilbert 弱序列紧性给弱收敛子列。凸下半连续函数的上图集范数闭且凸，因此由 Hahn–Banach 分离也是弱闭的，故 $f$ 弱下半连续；平方距离也弱下半连续。极小值于是由弱极限达到。凸性和平方距离的严格凸性给极小点唯一。这定义近端映射
$$
P_\lambda u=\operatorname{prox}_{\lambda f}(u)
=\arg\min_y\left(f(y)+\frac1{2\lambda}\|y-u\|^2\right).
$$

## 141.2 最优性等价与极大单调

若 $p=P_\lambda u$，取任意 $y\in\operatorname{dom}f$ 及 $0<t\le1$，比较 $p_t=p+t(y-p)$：
$$
0\le F_u(p_t)-F_u(p)
\le t(f(y)-f(p))+\frac t\lambda\langle p-u,y-p\rangle
+\frac{t^2}{2\lambda}\|y-p\|^2 .
$$
除以 $t$ 并令 $t\downarrow0$，得 $(u-p)/\lambda\in\partial f(p)$。反向若该次梯度关系成立，利用次梯度不等式和平方距离展开，
$$
F_u(y)-F_u(p)\ge
\langle(u-p)/\lambda,y-p\rangle
+\lambda^{-1}\langle p-u,y-p\rangle+\frac1{2\lambda}\|y-p\|^2
=\frac1{2\lambda}\|y-p\|^2.
$$
所以 $p$ 是唯一最小点。两方向给精确等价
$$
\boxed{p=P_\lambda u\quad\Longleftrightarrow\quad
(u-p)/\lambda\in\partial f(p).}
$$
于是对任意 $u$，已构造的 $p$ 令 $u\in p+\lambda\partial f(p)$，故 $I+\lambda\partial f$ 满射。由第139章 Minty 定理，$\partial f$ 极大单调，且
$$
P_\lambda=(I+\lambda\partial f)^{-1}.
$$
从前章可立即得到近端的坚定非扩张性，以及 $A_\lambda=(I-P_\lambda)/\lambda$ 的 $1/\lambda$-Lipschitz 界。另有 $P_\lambda x=x$ 当且仅当 $0\in\partial f(x)$，次微分定义又使这等价于 $x$ 为全局极小点。

## 141.3 Moreau 包络及明确梯度

定义有限值函数
$$
f_\lambda(u)=\inf_y\left(f(y)+\tfrac1{2\lambda}\|y-u\|^2\right)
=f(P_\lambda u)+\tfrac1{2\lambda}\|P_\lambda u-u\|^2.
$$
由仿射下界及某个有效点的比较，包络处处实值。它凸：给定 $u,v$ 及 $\theta\in[0,1]$，在 $\theta u+(1-\theta)v$ 处以 $\theta P_\lambda u+(1-\theta)P_\lambda v$ 作候选，使用 $f$ 和平方范数凸性即可得包络的凸性不等式。

令 $p=P_\lambda u,q=P_\lambda(u+h)$，$a=(u-p)/\lambda,b=(u+h-q)/\lambda$。在 $u+h$ 处以 $p$ 为候选，
$$
f_\lambda(u+h)-f_\lambda(u)\le\langle a,h\rangle+\frac{\|h\|^2}{2\lambda}.
$$
反向在 $u$ 处以 $q$ 为候选，
$$
f_\lambda(u+h)-f_\lambda(u)\ge\langle b,h\rangle-\frac{\|h\|^2}{2\lambda}.
$$
由前章 $A_\lambda$ 的 Lipschitz 性，$\|b-a\|\le\|h\|/\lambda$。两式因此夹出偏差 $f_\lambda(u+h)-f_\lambda(u)-\langle a,h\rangle=O(\|h\|^2)$（常数只依赖 $\lambda$），从而
$$
\boxed{\nabla f_\lambda(u)=\lambda^{-1}(u-P_\lambda u).}
$$
梯度是处处定义、$1/\lambda$-Lipschitz 的单值映射；函数即使不可微，其包络仍 Fréchet 可微。此外 $\nabla f_\lambda$ 还满足第140章的 $\lambda$-余强制不等式。

## 141.4 Fenchel 共轭与 Moreau 恒等式

对正常凸下半连续 $f$，定义 Fenchel 共轭
$$
f^*(a)=\sup_{x\in H}(\langle a,x\rangle-f(x)).
$$
它是连续仿射函数上确界，因而凸且下半连续。由于上一节的仿射下界，至少某个 $a$ 处上确界有限；与某个 $x$ 有效的比较又保证从不取 $-\infty$，故它也正常。由定义直接有 Fenchel 不等式 $f(x)+f^*(a)\ge\langle x,a\rangle$，其等号成立当且仅当 $a\in\partial f(x)$：这正表示 $\langle a,y\rangle-f(y)$ 在 $x$ 取得上确界。如果等号成立，则任意 $b$ 有
$$
f^*(b)\ge\langle b,x\rangle-f(x)
=f^*(a)+\langle x,b-a\rangle,
$$
故 $x\in\partial f^*(a)$。

现在令 $p=\operatorname{prox}_{\lambda f}(u)$、$a=(u-p)/\lambda$，则 $a\in\partial f(p)$ 而 $p\in\partial f^*(a)$。由近端等价，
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
注意对偶近端参数是 $1/\lambda$，输入是 $u/\lambda$，不能仅把原函数换成 $f^*$ 而保持所有尺度。

例如 $f(x)=|x|$ 于 $\mathbb R$，由共轭定义 $f^*$ 为区间 $[-1,1]$ 的指标（在区间内零，外部 $+\infty$）。对偶近端为到该区间投影，恒等式给 $P_\lambda u=u-\lambda P_{[-1,1]}(u/\lambda)=\operatorname{sgn}(u)(|u|-\lambda)_+$。另一方面直接代入包络可得 $|u|\le\lambda$ 时 $f_\lambda(u)=u^2/(2\lambda)$，$|u|>\lambda$ 时为 $|u|-\lambda/2$，体现绝对值在尖角附近被连续梯度的二次函数替代。

## 习题

<div data-mb-exercise="ch141-ex01">

由闭凸上图集严格分离建立连续仿射下界，并证明近端问题极小点存在唯一。

</div>
<div data-mb-exercise="ch141-ex02">

证明近端最小化与次梯度包含的等价，用 Minty 满射推出 $\partial f$ 极大单调。

</div>
<div data-mb-exercise="ch141-ex03">

证明 Moreau 包络凸、Fréchet 可微，且其梯度为 Yosida 映射。

</div>
<div data-mb-exercise="ch141-ex04">

由共轭定义证明 Fenchel 等号判据，并导出带准确参数的 Moreau 分解。

</div>
<div data-mb-exercise="ch141-ex05">

计算标量绝对值函数的共轭、近端与包络，核对包络梯度在连接点 $u=\pm\lambda$ 的连续性。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十一章)
