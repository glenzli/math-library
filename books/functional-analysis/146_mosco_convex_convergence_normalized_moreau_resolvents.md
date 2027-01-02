# 第一百四十六章 凸函数的 Mosco 收敛与归一化 Moreau 包络及预解

上一章讨论了极大单调关系在强预解意义下的收敛。若各关系为凸函数的次微分，还需讨论函数本身的收敛性。次微分不区分相差常数的凸函数，因此需要一个函数值归一化条件。本章证明一个固定参数的强预解收敛与单点包络值归一化条件等价于 Mosco 收敛，并给出近端极小值、最优点和变分极限的收敛性质。

## 146.1 Mosco 收敛的定义

设 $H$ 为实 Hilbert 空间、$f_j,f:H\to(-\infty,+\infty]$ 均为正常（至少一点有限）、范数下半连续凸函数。称 $f_j$ Mosco 收敛于 $f$（等式 $f_j\xrightarrow M f$），若以下两条件成立：

- 对任何 $x_j\rightharpoonup x$，有 $\liminf_j f_j(x_j)\ge f(x)$（弱下界）。
- 对每个 $x\in H$，存在 $x_j\to x$ 强收敛，满足 $\limsup_j f_j(x_j)\le f(x)$（强恢复）。

对于 $f(x)<\infty$，由弱下界可知恢复序列还满足 $f_j(x_j)\to f(x)$；若 $f(x)=+\infty$，常值序列即满足强恢复条件。弱下界亦对任意子列成立：若子列 $x_{j_k}\rightharpoonup x$，在其他指标取常值 $x$ 即得整个弱收敛序列，从而子列的下极限也至少为 $f(x)$。下文将使用这一子列性质。

对 $\lambda>0,z\in H$，沿用第141章的 Moreau 包络及近端映射记号：
$$
e_\lambda f(z)=\inf_{x\in H}\left(f(x)+\frac{\|x-z\|^2}{2\lambda}\right),
\qquad P_\lambda f(z)=\operatorname{prox}_{\lambda f}(z).
$$
由第141章，正常范数下半连续凸函数具有连续仿射下界；加上二次项后目标函数有有限下确界且具有强制性，由 Hilbert 空间有界序列的弱子列紧性及目标的弱下半连续性达到极小值，再由严格凸性知极小点唯一。因此包络处处为有限值函数，且 $P_\lambda f=J_{\lambda\partial f}$，包络的梯度为
$$
\nabla e_\lambda f(z)=\frac{z-P_\lambda f(z)}{\lambda},
$$
它的 Lipschitz 常数至多 $1/\lambda$（由 $I-J_{\lambda\partial f}$ 的坚定非扩张性）。

## 146.2 Mosco 收敛下的近端与包络收敛

固定 $z,\lambda$，令
$$
F_j(x)=f_j(x)+\frac{\|x-z\|^2}{2\lambda},\quad
F(x)=f(x)+\frac{\|x-z\|^2}{2\lambda},\quad
p_j=\operatorname{argmin}F_j,\quad p=\operatorname{argmin}F.
$$
先证明 $p_j$ 有界；并不假定随 $j$ 变化的 $f_j$ 具有统一仿射下界。

取 $y$ 使 $f(y)<\infty$，由 Mosco 强恢复条件取 $y_j\to y,f_j(y_j)\to f(y)$，故 $F_j(y_j)$ 当指标充分大时有一致上界。由极小性得 $F_j(p_j)\le F_j(y_j)\le M$。若存在子列 $\|p_{j_k}\|\to\infty$，则在该子列中
$$
f_j(p_j)\le M-\frac{\|p_j-z\|^2}{2\lambda}.
$$
令 $t_j=1/\|p_j-y_j\|\in(0,1)$（指标充分大时），构造 $q_j=(1-t_j)y_j+t_jp_j$。因为 $q_j-y_j$ 范数为一，$q_j$ 有界并有弱收敛子列。由凸性得
$$
f_j(q_j)\le (1-t_j)f_j(y_j)+t_jM-\frac{t_j}{2\lambda}\|p_j-z\|^2\longrightarrow-\infty .
$$
由于 $y_j\to y$，沿假设的无界子列有 $\|p_j-z\|/\|p_j\|\to1$、$\|p_j-y_j\|/\|p_j\|\to1$，故 $t_j\|p_j-z\|^2=\|p_j-z\|^2/\|p_j-y_j\|\to+\infty$。其余两项有界，故 $f_j(q_j)\to-\infty$。取有界序列 $q_j$ 的弱收敛子列，记极限为 $q$；由 Mosco 弱下界的子列性质得 $f(q)\le\liminf f_j(q_j)=-\infty$，与 $f$ 的正常性矛盾。因此近端点序列有界。

取 $p$ 的强恢复序列 $p_j^\sharp\to p$，其函数值收敛至 $f(p)$，故 $F_j(p_j^\sharp)\to F(p)$ 及 $\limsup_j F_j(p_j)\le F(p)<+\infty$。记 $L=\liminf_jF_j(p_j)$（暂允许为 $-\infty$），取趋于 $L$ 的子列；由有界性进一步提取弱收敛子列，记极限为 $q$。沿该子列，由 Mosco 弱下界 $\liminf f_j(p_j)\ge f(q)>-\infty$ 及二次项的弱下半连续性（且二次项非负），两者下极限可相加，得到
$$
F(p)\le F(q)\le L=\liminf_jF_j(p_j)\le\limsup_jF_j(p_j)\le F(p).
$$
因此 $L$ 有限，极小值收敛于 $F(p)$，且 $F(q)=F(p)$，由极小点唯一性得 $q=p$。为得到整个近端序列的强收敛，利用第141章近端最优性条件 $(z-p_j)/\lambda\in\partial f_j(p_j)$：对有限值的 $p_j^\sharp$（充分大 $j$ 时均有限）应用支撑不等式，并展开二次项，得
$$
F_j(p_j^\sharp)\ge F_j(p_j)+\frac1{2\lambda}\|p_j^\sharp-p_j\|^2 .
$$
两函数值均收敛于 $F(p)$，故 $\|p_j^\sharp-p_j\|\to0$，即 $p_j\to p$ 于范数。减去已收敛的二次项，还得 $f_j(p_j)\to f(p)$。所以
$$
\boxed{P_\lambda f_j(z)\to P_\lambda f(z),\qquad
e_\lambda f_j(z)\to e_\lambda f(z)}
$$
对全部 $\lambda>0,z\in H$ 成立。

## 146.3 归一化包络收敛与带值图点恢复

反之，设对某个 $\lambda_0>0$，对每个 $z$ 均满足强近端收敛
$$
P_{\lambda_0}f_j(z)\to P_{\lambda_0}f(z),
$$
并且存在一个固定 $z_0\in H$ 满足归一化条件
$$
e_{\lambda_0}f_j(z_0)\to e_{\lambda_0}f(z_0).
$$
定义 $G_j=e_{\lambda_0}f_j,G=e_{\lambda_0}f$。由包络梯度公式，$\nabla G_j(z)\to\nabla G(z)$ 对每个固定 $z$ 于范数成立。各梯度的 Lipschitz 常数均不超过 $1/\lambda_0$，因此沿 $z_0$ 到 $z$ 的线段有统一界
$$
\|\nabla G_j(z_0+t(z-z_0))\|
\le\|\nabla G_j(z_0)\|+\|z-z_0\|/\lambda_0
$$
且右端关于 $j$ 有界。由微积分基本定理及支配收敛定理得
$$
G_j(z)-G_j(z_0)
=\int_0^1\langle\nabla G_j(z_0+t(z-z_0)),z-z_0\rangle dt
\longrightarrow G(z)-G(z_0).
$$
因此同一参数下包络在各点的函数值逐点收敛，单点归一化足以确定函数值中的加法常数。

取任一图点 $(p,a)\in\operatorname{gra}\partial f$，置 $z=p+\lambda_0 a$，定义
$$
p_j=P_{\lambda_0}f_j(z),\qquad a_j=(z-p_j)/\lambda_0\in\partial f_j(p_j).
$$
由近端收敛有 $(p_j,a_j)\to(p,a)$ 强收敛。又由包络定义得
$$
f_j(p_j)=G_j(z)-\frac{\|z-p_j\|^2}{2\lambda_0}
\longrightarrow G(z)-\frac{\|z-p\|^2}{2\lambda_0}=f(p).
$$
由此得到带函数值收敛的图点强恢复性质。

## 146.4 带值图点恢复推出 Mosco 收敛

先证明次微分支撑公式
$$
f(x)=\sup_{(p,a)\in\operatorname{gra}\partial f}\big(f(p)+\langle a,x-p\rangle\big).
$$
由次微分定义，每个支撑表达式均 $\le f(x)$。反向不等式利用 $\lambda\downarrow0$ 时的近端点 $p_\lambda=P_\lambda f(x)$、$a_\lambda=(x-p_\lambda)/\lambda$。其支撑值为
$$
f(p_\lambda)+\langle a_\lambda,x-p_\lambda\rangle
=e_\lambda f(x)+\frac{\|x-p_\lambda\|^2}{2\lambda}\ge e_\lambda f(x).
$$
而 $e_\lambda f(x)\uparrow f(x)$ 于 $\lambda\downarrow0$（包括 $f(x)=+\infty$）：单调性来自二次惩罚；若包络沿小 $\lambda$ 有有界上界，取仿射下界 $f(y)\ge\langle b,y\rangle+c$，记统一上界为 $M$、$r_\lambda=\|p_\lambda-x\|$，则 $M\ge e_\lambda f(x)\ge\langle b,x\rangle+c-\|b\|r_\lambda+r_\lambda^2/(2\lambda)$。由 $\|b\|r_\lambda\le r_\lambda^2/(4\lambda)+\lambda\|b\|^2$，可知 $r_\lambda^2\le4\lambda(M-\langle b,x\rangle-c+\lambda\|b\|^2)$，因此 $p_\lambda\to x$。由下半连续，$\liminf e_\lambda f(x)\ge\liminf f(p_\lambda)\ge f(x)$。有限 $f(x)$ 时由候选点 $x$ 给包络上界，无穷情形若始终有界则上述下界矛盾。因此支撑公式成立。对于有限 $f(x)$，同论证还给 $p_\lambda\to x,f(p_\lambda)\to f(x)$（由 $f(p_\lambda)\le e_\lambda f(x)\le f(x)$ 和下半连续）。

若 $x_j\rightharpoonup x$，任取图点 $(p,a)$ 和146.3节的带函数值强恢复点 $(p_j,a_j)$。由次微分不等式
$$
f_j(x_j)\ge f_j(p_j)+\langle a_j,x_j-p_j\rangle\longrightarrow
f(p)+\langle a,x-p\rangle .
$$
因为 $x_j$ 有界且 $a_j$ 强收敛，相应强弱内积项收敛。对所有图点取上确界，得到 $\liminf_j f_j(x_j)\ge f(x)$，即 Mosco 弱下界。

若 $f(x)<+\infty$，任取正参数 $\lambda_k\downarrow0$，由包络恢复证明知 $p^k=P_{\lambda_k}f(x)\to x$ 且 $f(p^k)\to f(x)$。每个 $a^k=(x-p^k)/\lambda_k$ 属于 $\partial f(p^k)$。由146.3节，对每个固定 $k$ 选取带值恢复点 $p_j^k\to p^k$ 且 $f_j(p_j^k)\to f(p^k)$。递归选取严格递增的正整数 $J_k$，使所有 $j\ge J_k$ 都有 $\|p_j^k-p^k\|+|f_j(p_j^k)-f(p^k)|\le1/k$（其中 $f_j(p_j^k)$ 为有限值）。对 $J_k\le j<J_{k+1}$ 令 $x_j=p_j^k$，在初始有限个指标任取 $x_j=x$。随着 $j\to\infty$，对应的 $k\to\infty$，由三角不等式得 $x_j\to x$ 且 $f_j(x_j)\to f(x)$。若 $f(x)=+\infty$，常值序列即满足强恢复条件。因此 Mosco 收敛的两个条件均成立。

综上，有
$$
\boxed{f_j\xrightarrow M f
\iff\left(P_{\lambda_0}f_j(z)\to P_{\lambda_0}f(z)\text{ 强收敛 }\forall z,\,
e_{\lambda_0}f_j(z_0)\to e_{\lambda_0}f(z_0)\right)}
$$
该等价关系对任一固定 $\lambda_0>0,z_0\in H$ 成立。若只要求近端点收敛而省去归一化，取 $f_j=f+j$，各次微分及近端映射均与 $f$ 完全相同，但在任何有限值点均不满足强恢复条件：下半连续给 $x_j\to x$ 时 $\liminf f(x_j)\ge f(x)>-\infty$，故 $f_j(x_j)\to+\infty$。故仅有强预解收敛不足以保证 Mosco 收敛。

## 习题

<div data-mb-exercise="ch146-ex01">

由 Mosco 条件证明近端极小点的有界性，说明为何无须假设各 $f_j$ 有统一仿射下界。

</div>
<div data-mb-exercise="ch146-ex02">

在近端极小点有界的条件下，证明极小值收敛和近端点强收敛，并证明相应函数值的收敛性。

</div>
<div data-mb-exercise="ch146-ex03">

从一个固定参数的强近端收敛及单点包络归一化推导包络在各点的函数值收敛及带函数值的图点强恢复。

</div>
<div data-mb-exercise="ch146-ex04">

证明次微分支撑公式及 $\lambda\downarrow0$ 的 Moreau 包络恢复；用图点恢复证明 Mosco 的弱下界和强恢复。

</div>
<div data-mb-exercise="ch146-ex05">

给出省略包络值归一化时的反例。对 $f_j(x)=j|x|^2/2$ 在 $\mathbb R$ 上的例子，直接证明 Mosco 极限为 $\iota_{\{0\}}$ 并验证近端和包络极限。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十六章)
