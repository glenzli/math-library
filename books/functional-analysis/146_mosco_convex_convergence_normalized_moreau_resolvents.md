# 第一百四十六章 凸函数的 Mosco 收敛与归一化 Moreau 预解等价

上一章讨论了极大单调关系在强预解意义下的收敛。若这些关系来自凸函数的次微分，则原函数本身如何收敛？次微分不能区分相差常数的凸函数，因此需要一个函数值归一化条件。本章证明一个尺度上的强预解收敛加归一化值等价于 Mosco 收敛，并给出近端极小值、最优点和变分极限的具体传递。

## 146.1 弱下界与强恢复

设 $H$ 为实 Hilbert 空间、$f_j,f:H\to(-\infty,+\infty]$ 均为适当下半连续凸函数。称 $f_j$ Mosco 收敛于 $f$（等式 $f_j\xrightarrow M f$），若以下两条件成立：

- 对任何 $x_j\rightharpoonup x$，有 $\liminf_j f_j(x_j)\ge f(x)$（弱下界）。
- 对每个 $x\in H$，存在 $x_j\to x$ 强收敛，满足 $\limsup_j f_j(x_j)\le f(x)$（强恢复）。

对于 $f(x)<\infty$，恢复序列同时由弱下界得到 $f_j(x_j)\to f(x)$；而 $f(x)=+\infty$ 时强恢复条件自动由常数序列满足。弱下界还能用于任意子列：若子列 $x_{j_k}\rightharpoonup x$，在其他指标补成常值 $x$ 就得一个全序列弱收敛，从而子列的下极限也至少为 $f(x)$。这点在下面的紧性反证中有用。

对 $\lambda>0,z\in H$，记第141章的 Moreau 包络及近端点：
$$
e_\lambda f(z)=\inf_{x\in H}\left(f(x)+\frac{\|x-z\|^2}{2\lambda}\right),
\qquad P_\lambda f(z)=\operatorname{prox}_{\lambda f}(z).
$$
因为适当下半连续凸函数有连续仿射下界（由闭凸上图的分离得到，第141章使用过此事实），二次项保证极小点存在且唯一，包络有限。又 $P_\lambda f=J_{\lambda\partial f}$，并有包络梯度
$$
\nabla e_\lambda f(z)=\frac{z-P_\lambda f(z)}{\lambda},
$$
它的 Lipschitz 常数至多 $1/\lambda$（因 $I-J_{\lambda\partial f}$ 坚定非扩张）。

## 146.2 Mosco 条件推出近端点及包络的强稳定性

固定 $z,\lambda$，令
$$
F_j(x)=f_j(x)+\frac{\|x-z\|^2}{2\lambda},\quad
F(x)=f(x)+\frac{\|x-z\|^2}{2\lambda},\quad
p_j=\operatorname{argmin}F_j,\quad p=\operatorname{argmin}F.
$$
需要先证明 $p_j$ 有界；不能默许随 $j$ 变化的 $f_j$ 共享某个仿射下界。

选择某个 $y$ 使 $f(y)<\infty$，由 Mosco 恢复选 $y_j\to y,f_j(y_j)\to f(y)$，故 $F_j(y_j)$ 有一致上界（忽略初始有限项）。极小性给 $F_j(p_j)\le F_j(y_j)\le M$。如果存在 $\|p_{j_k}\|\to\infty$，则在该子列中
$$
f_j(p_j)\le M-\frac{\|p_j-z\|^2}{2\lambda}.
$$
令 $t_j=1/\|p_j-y_j\|\in(0,1)$（充分晚），构造 $q_j=(1-t_j)y_j+t_jp_j$。因为 $q_j-y_j$ 模为一，$q_j$ 有界并有弱收敛子列。凸性给
$$
f_j(q_j)\le (1-t_j)f_j(y_j)+t_jM-\frac{t_j}{2\lambda}\|p_j-z\|^2\longrightarrow-\infty .
$$
最后一项趋 $-\infty$，因为 $t_j$ 为 $1/\|p_j-y_j\|$，而 $y_j,z$ 有界，使该商与 $\|p_j\|$ 同阶。沿弱收敛子列使用 Mosco 弱下界，推出极限点的 $f$ 值 $\le-\infty$，违反适当性。故 $p_j$ 有界。

接着由 $p$ 的强恢复 $p_j^\sharp\to p$ 且 $F_j(p_j^\sharp)\to F(p)$，得 $\limsup_jF_j(p_j)\le F(p)$。取实现最低极限的子列并从有界 $p_j$ 提取弱极限 $q$，由 Mosco 弱下界及二次范数弱下半连续性，
$$
F(p)\le F(q)\le\liminf_jF_j(p_j)\le F(p).
$$
因此极小值收敛到 $F(p)$，并且由唯一性 $q=p$。若最低极限先假设为 $-\infty$，同一弱下界会矛盾，故上述论证也涵盖这种可能。最后利用 $F_j$ 的 $1/\lambda$ 强凸性与极小性（或近端点次微分条件）：
$$
F_j(p_j^\sharp)\ge F_j(p_j)+\frac1{2\lambda}\|p_j^\sharp-p_j\|^2 .
$$
两函数值同趋 $F(p)$，故 $\|p_j^\sharp-p_j\|\to0$，即 $p_j\to p$ 强收敛。扣去收敛的二次项，还得 $f_j(p_j)\to f(p)$。所以
$$
\boxed{P_\lambda f_j(z)\to P_\lambda f(z),\qquad
e_\lambda f_j(z)\to e_\lambda f(z)}
$$
对全部 $\lambda>0,z\in H$ 成立。

## 146.3 归一化包络值如何传播到整个图

现在反向假设对某个 $\lambda_0>0$，所有 $z$ 有强近端收敛
$$
P_{\lambda_0}f_j(z)\to P_{\lambda_0}f(z),
$$
并且存在一个固定 $z_0\in H$ 满足归一化条件
$$
e_{\lambda_0}f_j(z_0)\to e_{\lambda_0}f(z_0).
$$
定义 $G_j=e_{\lambda_0}f_j,G=e_{\lambda_0}f$。由包络梯度公式，$\nabla G_j(z)\to\nabla G(z)$ 对每个固定 $z$ 强成立。梯度 Lipschitz 常数统一为 $1/\lambda_0$，因此沿 $z_0$ 到 $z$ 的线段有统一界
$$
\|\nabla G_j(z_0+t(z-z_0))\|
\le\|\nabla G_j(z_0)\|+\|z-z_0\|/\lambda_0
$$
且右端关于 $j$ 有界。沿线积分和支配收敛给
$$
G_j(z)-G_j(z_0)
=\int_0^1\langle\nabla G_j(z_0+t(z-z_0)),z-z_0\rangle dt
\longrightarrow G(z)-G(z_0).
$$
因此同一尺度的全部包络值逐点收敛，单点归一化已经足够消除未知的加法常数。

给任一图点 $(p,a)\in\operatorname{gra}\partial f$，置 $z=p+\lambda_0 a$，令
$$
p_j=P_{\lambda_0}f_j(z),\qquad a_j=(z-p_j)/\lambda_0\in\partial f_j(p_j).
$$
由近端收敛有 $(p_j,a_j)\to(p,a)$ 强收敛。又包络定义恰给
$$
f_j(p_j)=G_j(z)-\frac{\|z-p_j\|^2}{2\lambda_0}
\longrightarrow G(z)-\frac{\|z-p\|^2}{2\lambda_0}=f(p).
$$
这是一条带函数值的图点强恢复，比仅仅上一章的图恢复多出了值的一致性。

## 146.4 从图点恢复全部 Mosco 条件

先证明次微分支撑公式
$$
f(x)=\sup_{(p,a)\in\operatorname{gra}\partial f}\big(f(p)+\langle a,x-p\rangle\big).
$$
每个候选都 $\le f(x)$，由次微分定义。反向用 $\lambda\downarrow0$ 的近端点 $p_\lambda=P_\lambda f(x)$、$a_\lambda=(x-p_\lambda)/\lambda$。其支撑值为
$$
f(p_\lambda)+\langle a_\lambda,x-p_\lambda\rangle
=e_\lambda f(x)+\frac{\|x-p_\lambda\|^2}{2\lambda}\ge e_\lambda f(x).
$$
而 $e_\lambda f(x)\uparrow f(x)$ 于 $\lambda\downarrow0$（包括 $f(x)=+\infty$）：单调性来自二次惩罚；若包络沿小 $\lambda$ 有有界上界，取仿射下界 $f(y)\ge\langle b,y\rangle+c$，它给 $e_\lambda f(x)\ge\langle b,p_\lambda\rangle+c+\|p_\lambda-x\|^2/(2\lambda)$，完成平方或解二次不等式即知 $\|p_\lambda-x\|\to0$。由下半连续，$\liminf e_\lambda f(x)\ge\liminf f(p_\lambda)\ge f(x)$。有限 $f(x)$ 时由候选点 $x$ 给包络上界，无穷情形若始终有界则上述下界矛盾。因此支撑公式成立。对于有限 $f(x)$，同论证还给 $p_\lambda\to x,f(p_\lambda)\to f(x)$（由 $f(p_\lambda)\le e_\lambda f(x)\le f(x)$ 和下半连续）。

现在若 $x_j\rightharpoonup x$，取任意图点 $(p,a)$ 和第3节的带值强恢复点 $(p_j,a_j)$。由次微分不等式
$$
f_j(x_j)\ge f_j(p_j)+\langle a_j,x_j-p_j\rangle\longrightarrow
f(p)+\langle a,x-p\rangle .
$$
因为 $x_j$ 有界且 $a_j$ 强收敛，混合项确实收敛。再对全部图点取上确界，得到 $\liminf_j f_j(x_j)\ge f(x)$，即 Mosco 弱下界。

对 $f(x)<\infty$，任选 $\lambda_k\downarrow0$，$p^k=P_{\lambda_k}f(x)\to x$ 且 $f(p^k)\to f(x)$。对于每个 $k$ 固定，$a^k=(x-p^k)/\lambda_k$ 是对应次微分值，由第3节取恢复点 $p_j^k\to p^k$ 且 $f_j(p_j^k)\to f(p^k)$。选严格递增 $J_k$ 使当 $j\ge J_k$，两项误差均小于 $1/k$；对 $J_k\le j<J_{k+1}$ 取 $x_j=p_j^k$（初始有限项任选）。于是 $x_j\to x$ 且 $f_j(x_j)\to f(x)$。当 $f(x)=+\infty$ 时取常值序列即满足强恢复要求。因此得到 Mosco 收敛。

结合第2节和第3、4节，结论是
$$
\boxed{f_j\xrightarrow M f
\iff\left(P_{\lambda_0}f_j(z)\to P_{\lambda_0}f(z)\text{ 强收敛 }\forall z,\,
e_{\lambda_0}f_j(z_0)\to e_{\lambda_0}f(z_0)\right)}
$$
对任一固定 $\lambda_0>0,z_0\in H$ 成立。若只要求近端点收敛而省去归一化，取 $f_j=f+j$，所有次微分及近端点与 $f$ 完全相同，但在任一有限值点的强恢复无法成立：下半连续给 $x_j\to x$ 时 $\liminf f(x_j)\ge f(x)>-\infty$，故 $f_j(x_j)\to+\infty$。归一化条件因此是真正必要的，而非仅为了方便证明。

## 习题

<div data-mb-exercise="ch146-ex01">

由 Mosco 条件证明近端极小点的有界性，特别说明为何无需假设各 $f_j$ 有统一仿射下界。

</div>
<div data-mb-exercise="ch146-ex02">

在已知近端极小点有界后，证明极小值收敛和近端点强收敛，并获得相应函数值收敛。

</div>
<div data-mb-exercise="ch146-ex03">

从一个尺度的强近端收敛及单点包络归一化推导所有点的包络值收敛及带函数值的强图恢复。

</div>
<div data-mb-exercise="ch146-ex04">

证明次微分支撑公式及 $\lambda\downarrow0$ 的 Moreau 包络恢复；用图点恢复证明 Mosco 的弱下界和强恢复。

</div>
<div data-mb-exercise="ch146-ex05">

给出省略包络值归一化时的反例。对 $f_j(x)=j|x|^2/2$ 在 $\mathbb R$ 上的例子，直接证明 Mosco 极限为 $\iota_{\{0\}}$ 并核对近端和包络极限。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十六章)
