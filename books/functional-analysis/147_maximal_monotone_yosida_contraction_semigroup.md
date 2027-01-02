# 第一百四十七章 极大单调关系的 Yosida 流与非线性收缩半群

前几章讨论了极大单调关系的预解及近端算法。本章利用预解构造连续时间演化：对于可能多值或无界的原关系，可通过 Yosida 单值近似的常微分方程构造非线性收缩半群。证明依据近似流的速度界与两种正则化参数之间的一致 Cauchy 估计；不要求原关系为 Lipschitz 单值映射。

## 147.1 Yosida 近似的全局常微分方程

设 $H$ 为实 Hilbert 空间，$A:H\rightrightarrows H$ 为极大单调关系，记 $D(A)=\{x:A x\ne\varnothing\}$。第139、140章建立了
$$
J_\lambda=(I+\lambda A)^{-1},\quad A_\lambda=(I-J_\lambda)/\lambda,\quad
A_\lambda x\in A(J_\lambda x),\quad J_\lambda x=x-\lambda A_\lambda x
$$
对每个 $\lambda>0$ 和 $x\in H$ 成立；$J_\lambda$ 坚定非扩张，$A_\lambda$ 单值、单调、全局 $1/\lambda$-Lipschitz。特别地，对 $x\in D(A),a\in A x$，对图点 $(J_\lambda x,A_\lambda x)$ 与给定图点应用单调性，
$$
\langle A_\lambda x-a,J_\lambda x-x\rangle
=-\lambda\langle A_\lambda x-a,A_\lambda x\rangle\ge0,
$$
所以 $\|A_\lambda x\|\le\|a\|$。

考虑正则化初值问题
$$
u_\lambda'(t)=-A_\lambda u_\lambda(t),\qquad u_\lambda(0)=x.
$$
由于右端全局 Lipschitz，Hilbert 空间的 Picard 迭代构造唯一全时间的 $C^1$ 解：可以在长度小于 Lipschitz 常数倒数的时间段中用 Banach 不动点定理，逐段接续得到任意有限正向时间的解。记 $S_\lambda(t)x=u_\lambda(t)$。自治与唯一性给 $S_\lambda(t+s)=S_\lambda(t)S_\lambda(s)$，$S_\lambda(0)=I$。由单调性，
$$
\frac12\frac d{dt}\|S_\lambda(t)x-S_\lambda(t)y\|^2
=-\langle A_\lambda S_\lambda(t)x-A_\lambda S_\lambda(t)y,S_\lambda(t)x-S_\lambda(t)y\rangle\le0 .
$$
因此 $S_\lambda(t)$ 为收缩映射。

正则化轨道的速度范数实际上单调非增。对任意 $t\ge s\ge0$、$h>0$，由半群律与收缩性，$\|S_\lambda(t+h)x-S_\lambda(t)x\|\le\|S_\lambda(s+h)x-S_\lambda(s)x\|$。特别取 $s=0$，得
$$
\|S_\lambda(t+h)x-S_\lambda(t)x\|
\le\|S_\lambda(h)x-x\|.
$$
两端除以正 $h$ 并令 $h\downarrow0$，由轨道为 $C^1$ 函数，得到 $\|A_\lambda S_\lambda(t)x\|\le\|A_\lambda S_\lambda(s)x\|$（$t\ge s$）；特别取 $s=0$ 得
$$
\|A_\lambda S_\lambda(t)x\|\le\|A_\lambda x\|.
$$
若初点 $x\in D(A)$，取任意 $a\in A x$ 并令 $M=\|a\|$，于是任意非负时间及任意 $\lambda>0$ 对应的速度范数均不超过 $M$。

## 147.2 Yosida 正则化轨道的 Cauchy 估计

固定 $x\in D(A)$，任取正参数 $\lambda,\mu>0$，记 $u_\lambda=S_\lambda(\cdot)x,\ u_\mu=S_\mu(\cdot)x$，以及 $p=A_\lambda u_\lambda,\ q=A_\mu u_\mu$。两个对应图点为 $(u_\lambda-\lambda p,p)$、$(u_\mu-\mu q,q)$，由原关系的单调性，
$$
\langle p-q,u_\lambda-u_\mu\rangle
\ge\langle p-q,\lambda p-\mu q\rangle
=\lambda\|p\|^2+\mu\|q\|^2-(\lambda+\mu)\langle p,q\rangle .
$$
由147.1节的估计 $\|p\|,\|q\|\le M$，右侧不小于 $-(\lambda+\mu)M^2$。又
$$
\frac12\frac d{dt}\|u_\lambda-u_\mu\|^2
=-\langle u_\lambda-u_\mu,p-q\rangle
\le(\lambda+\mu)M^2.
$$
由初值相同，积分得
$$
\boxed{\|S_\lambda(t)x-S_\mu(t)x\|\le M\sqrt{2t(\lambda+\mu)}.}
$$
对任意固定 $T<\infty$，上界对 $0\le t\le T$ 一致成立，且随 $\lambda,\mu\downarrow0$ 趋于零。由 Banach 空间 $C([0,T];H)$ 的完备性，$S_\lambda(\cdot)x$ 存在一致范数极限；不同 $T$ 上的极限由唯一性相容，记为 $S(\cdot)x$。在上述不等式中令 $\mu\downarrow0$，得到
$$
\|S_\lambda(t)x-S(t)x\|\le M\sqrt{2t\lambda}.
$$
并且 $S(t)x$ 作为时间的函数为 $M$-Lipschitz 连续。由于 $J_\lambda u_\lambda(t)\in D(A)$ 且 $\|J_\lambda u_\lambda(t)-u_\lambda(t)\|\le\lambda M$，故每一极限值属于 $\overline{D(A)}$。

## 147.3 极大单调演化包含式的强解

要识别极限为真实演化，必须处理原关系的多值与弱闭性。固定 $T>0$，$p_\lambda=A_\lambda u_\lambda$ 在 Bochner 空间 $L^2(0,T;H)$ 有界，取 $\lambda_j\downarrow0$ 子列使 $p_{\lambda_j}\rightharpoonup p$ 于该 Hilbert 空间。用积分式 $u_{\lambda_j}(t)=x-\int_0^t p_{\lambda_j}(s)ds$。固定 $t$ 时该积分是 $L^2(0,T;H)$ 到 $H$ 的有界线性映射，故右侧弱收敛到 $x-\int_0^t p(s)ds$，而左侧由轨道一致收敛强趋 $u(t)$，其中 $u=S(\cdot)x$。由弱极限唯一性得 $u(t)=x-\int_0^t p(s)ds$，故 $u'=-p$ 几乎处处。$u$ 为 $M$-Lipschitz（也可通过 $L^2$ 弱极限归属闭凸集合 $\{v:\|v(t)\|\le M\ {\rm a.e.}\}$ 得速度界），因而绝对连续。

记 $v_j=u_{\lambda_j}-\lambda_j p_{\lambda_j}$，则 $v_j\to u$ 在 $L^2$ 中强收敛，且 $p_{\lambda_j}(t)\in A(v_j(t))$。为由强弱收敛证明极限图归属，避免对不可数个固定图点逐一排除零测集，取依赖时间的测试图点
$$
z(t)=J_1(u(t)+p(t)),\qquad b(t)=u(t)+p(t)-z(t)\in A(z(t)).
$$
由于 $u,p\in L^2(0,T;H)$ 为强可测函数，连续映射 $J_1$ 保持强可测性（取简单函数近似并应用连续性），且 $\|J_1w\|\le\|w\|+\|J_1 0\|$。有限时间长度保证常向量属于 $L^2$，故 $z$ 与 $b=u+p-z$ 均为 Bochner 平方可积。对每个 $j$，在相应满测度集上由单调性逐时得非负内积，再由 Cauchy–Schwarz 知可积，因而
$$
\int_0^T\langle v_j-z,p_{\lambda_j}-b\rangle dt\ge0.
$$
两个因子分别强收敛、弱收敛，故取极限得 $\int\langle u-z,p-b\rangle\ge0$。而 $p-b=z-u$，所以该积分恰为 $-\|u-z\|_{L^2}^2$。故 $u=z$ 几乎处处，由定义 $p=b\in A u$ 几乎处处。由此证明
$$
u'(t)+A u(t)\ni0\quad\text{a.e. }t,\qquad u(0)=x .
$$
在每个有界时间区间绝对连续、几乎处处满足包含式的解称为强解。

任取两条局部绝对连续强解 $u,v$，在二者均可微且满足包含式的满测度集合上，$-u'(t)\in Au(t)$、$-v'(t)\in Av(t)$。平方距离的绝对连续性及单调性给 $\tfrac12(\|u-v\|^2)'=-\langle u-v,(-u')-(-v')\rangle\le0$ 几乎处处。积分后得收缩性，特别地同一初值的解唯一。若 $A$ 为 $\alpha$-强单调关系（$\alpha>0$），则上述半平方距离的导数不超过 $-\alpha\|u-v\|^2$，即 $\frac{d}{dt}\|u-v\|^2\le-2\alpha\|u-v\|^2$；乘以积分因子 $e^{2\alpha t}$ 并积分后开平方得
$$
\|S(t)x-S(t)y\|\le e^{-\alpha t}\|x-y\|\quad(x,y\in D(A)).
$$
此证明无须假设原关系是可微映射。

## 147.4 收缩半群在定义域闭包上的构造

记 $X=\overline{D(A)}$。147.2节首先处理定义域内的初值。对任意 $x\in X$，取 $x_m\in D(A)$、$x_m\to x$。由 $S_\lambda$ 的收缩性，对任意 $0\le t\le T$，
$$
\|S_\lambda(t)x-S_\mu(t)x\|
\le2\|x-x_m\|+\|S_\lambda(t)x_m-S_\mu(t)x_m\|.
$$
先取充分大的 $m$，再令 $\lambda,\mu$ 趋零，即可得到一致 Cauchy 性。因此 $S(t)x$ 对所有 $x\in X$ 均在紧时间区间由一致极限定义，为连续轨道，$S(0)x=x$。收缩性在逐点范数极限下保持，故，$S(t)$ 为收缩；又 $S(t)x_m\in X$ 且收敛到 $S(t)x$，故半群取值于 $X$。

为证明半群律，无须假定 $S_\lambda(s)x$ 本身在 $X$。因为 $S_\lambda(t)$ 在全 Hilbert 空间定义且收缩，所以
$$
\begin{aligned}
\|S_\lambda(t)S_\lambda(s)x-S(t)S(s)x\|
&\le\|S_\lambda(s)x-S(s)x\|\\
&\quad+\|S_\lambda(t)S(s)x-S(t)S(s)x\|\to0.
\end{aligned}
$$
左端差的第一项等于 $S_\lambda(t+s)x$，取极限得到 $S(t+s)=S(t)S(s)$。强单调性下的指数收缩估计亦由定义域的稠密性推广至 $X$。对一般 $X$ 初值，此处只建立连续收缩半群（又称延拓解）；尚未证明轨道在初时刻具有有界速度，亦未证明每个时刻均属于 $D(A)$。

例如 $H=\mathbb R$、$A=\partial|x|$，当 $x\ne0$ 时 $Ax=\{\operatorname{sgn}x\}$，当 $x=0$ 时为 $[-1,1]$。其流为
$$
S(t)x=\operatorname{sgn}(x)\max(|x|-t,0).
$$
直接核对除进入零点的时刻外，衰减段速度为 $-\operatorname{sgn}x$、停住时速度零，故为强解；唯一性保证与 Yosida 极限相同。这个例子包含从非平衡初值出发有限时间到达停滞态的非光滑演化。相反，自治全局 Lipschitz 单值向量场的解若在有限时刻到达平衡点，由反向时间方程的唯一性（向量场取负后仍 Lipschitz），此前的轨道也必恒为该平衡点。

![绝对值次微分流与 Yosida 正则化轨道比较](assets/ch147-yosida-absolute-value-flow.svg)

图147.1　取初值2，比较极限轨道与参数1、1/4的 Yosida 正则化轨道（指数段由显式公式采样绘制）。极限轨道在有限时间达到零点，正则化轨道则仅渐近衰减。

## 习题

<div data-mb-exercise="ch147-ex01">

证明 Yosida 正则化的全局流、收缩性及速度范数的单调性，特别地，在初值属于 $D(A)$ 时建立一致速度估计。

</div>
<div data-mb-exercise="ch147-ex02">

从原关系图上的单调性证明两种正则化流的一致 Cauchy 估计，并给出正则化轨道与极限轨道之间的误差估计。

</div>
<div data-mb-exercise="ch147-ex03">

证明正则化极限是包含式的强解，使用依赖时间的预解图测试证明极限图归属，并给出唯一性。

</div>
<div data-mb-exercise="ch147-ex04">

将半群延拓至 $\overline{D(A)}$ 并证明半群律；若原关系强单调，证明指数收缩。

</div>
<div data-mb-exercise="ch147-ex05">

求 $\partial|x|$ 的一维流，推导其 Yosida 近似的显式公式并证明极限轨道在有限时间达到零点。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十七章)
