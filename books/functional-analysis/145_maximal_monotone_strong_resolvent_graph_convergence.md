# 第一百四十五章 极大单调关系的强预解收敛与图逼近

近端、分裂和隐式时间步算法可应用于一列近似关系。为考察关系收敛向预解收敛的传递，本章以 Minty 参数化建立单参数强预解收敛、任意正参数强预解收敛与图点强恢复的等价性，并说明图的弱闭性判据与不动点稳定性的适用条件。

## 145.1 强预解与强图点恢复

设 $H$ 为实 Hilbert 空间，$A_j,A:H\rightrightarrows H$ 为极大单调关系，$j\in\mathbb N$。记
$$
J_{j,\lambda}=(I+\lambda A_j)^{-1},\qquad J_\lambda=(I+\lambda A)^{-1},\qquad \lambda>0 .
$$
由第139章，各预解在全空间上单值且坚定非扩张。称在参数 $\lambda$ 下强预解收敛，是指对每个固定 $z\in H$，$J_{j,\lambda}z\to J_\lambda z$ 于范数。此为逐点范数收敛，并非算子范数收敛，亦无须关于所有有界集一致收敛。

考虑以下三个条件：

1. 对某个 $\lambda_0>0$，在参数 $\lambda_0$ 强预解收敛。
2. 对任意 $\lambda>0$，强预解收敛。
3. 对任一 $(p,a)\in\operatorname{gra}A$，存在 $(p_j,a_j)\in\operatorname{gra}A_j$，使 $p_j\to p$、$a_j\to a$ 均于范数收敛。

**定理。** 上述三个条件等价。

证明 $1\Rightarrow3$：任取图点，设 $z=p+\lambda_0a$，则 $p=J_{\lambda_0}z$。令
$$
p_j=J_{j,\lambda_0}z,\qquad a_j=(z-p_j)/\lambda_0 .
$$
由预解定义有 $a_j\in A_jp_j$，且由强预解收敛性，两个分量分别强收敛于 $p,a$。

证明 $3\Rightarrow2$：任取 $\lambda>0,z\in H$，令 $p=J_\lambda z,a=(z-p)/\lambda\in Ap$。由图点的强恢复性质，$z_j=p_j+\lambda a_j\to z$，且 $J_{j,\lambda}z_j=p_j$。由非扩张性得
$$
\|J_{j,\lambda}z-J_\lambda z\|
\le\|z-z_j\|+\|p_j-p\|\to0 .
$$
而 $2\Rightarrow1$ 显然。此证明对任意正参数均适用，无须比较不同参数的预解迭代是否构成压缩。

若 $z_j\to z$ 于范数，则 $\|J_{j,\lambda}z_j-J_\lambda z\|\le\|z_j-z\|+\|J_{j,\lambda}z-J_\lambda z\|\to0$。在固定 $\lambda>0$ 下，$A_{j,\lambda}z_j=(z_j-J_{j,\lambda}z_j)/\lambda\to A_\lambda z$ 于范数，不能直接推广至正则化参数随指标同时趋于零的情形。例如在实直线上取 $A_jx=jx-1$，它为极大单调（$I+\lambda A_j$ 满射），且 $J_{j,\lambda}z=(z+\lambda)/(1+j\lambda)\to0$ 对每个固定正 $\lambda$ 和 $z$ 成立。极限关系为 $A=N_{\{0\}}$，其预解恒为零且 $A^0(0)=0$。但若 $\lambda_j=j^{-2}$，则 $A_{j,\lambda_j}0=-1/(1+j\lambda_j)\to-1\ne A^0(0)$。所以即使在极限定义域内的固定输入，两个参数的联合极限也需额外条件。

## 145.2 变图的弱极限与内积上极限条件

上述等价还推出一个弱极限的图归属判据。设强预解收敛成立，且 $(x_j,y_j)\in\operatorname{gra}A_j$ 满足
$$
x_j\rightharpoonup x,\qquad y_j\rightharpoonup y,\qquad
\limsup_{j\to\infty}\langle x_j,y_j\rangle\le\langle x,y\rangle .
$$
则 $(x,y)\in\operatorname{gra}A$。证明：取任意 $(p,a)\in\operatorname{gra}A$，由145.1节取强恢复图点 $(p_j,a_j)\in\operatorname{gra}A_j$。由单调性得
$$
0\le\langle x_j-p_j,y_j-a_j\rangle
=\langle x_j,y_j\rangle-\langle x_j,a_j\rangle
-\langle p_j,y_j\rangle+\langle p_j,a_j\rangle .
$$
例如 $\langle x_j,a_j\rangle=\langle x_j,a\rangle+\langle x_j,a_j-a\rangle\to\langle x,a\rangle$，其中第二项由弱收敛列 $x_j$ 的有界性趋零；另一个强弱项同理，$\langle p_j,a_j\rangle\to\langle p,a\rangle$。对上述单调不等式取上极限并代入配对上极限假设，得 $0\le\langle x,y\rangle-\langle x,a\rangle-\langle p,y\rangle+\langle p,a\rangle=\langle x-p,y-a\rangle$。对任意 $(p,a)\in\operatorname{gra}A$ 成立，由极大单调性得 $(x,y)\in\operatorname{gra}A$。特别地，若 $x_j$ 或 $y_j$ 至少一个分量强收敛，内积收敛于极限内积，附加条件即成立；双弱收敛一般不足以保证此条件。

即使单个极大单调关系的图也未必弱–弱序列闭。在实 Hilbert 空间 $H=\ell^2$ 上取 $f(x)=\|x\|^4/4$，它连续凸（因范数凸且 $s\mapsto s^4/4$ 在 $[0,\infty)$ 上凸、单调非减）。由范数平方及标量函数的 Fréchet 微分法则，$\nabla f(x)=\|x\|^2x$。令 $A=\partial f$，其为单值极大单调关系，即 $Ax=\{\|x\|^2x\}$，以下将单值关系写作相应算子。取标准正交基 $e_j$，令 $x_j=e_1+e_j$（$j\ge2$），则 $x_j\rightharpoonup e_1$，而 $Ax_j=2e_1+2e_j\rightharpoonup2e_1\ne Ae_1$。由于 $\langle x_j,Ax_j\rangle=4>\langle e_1,2e_1\rangle=2$，附加配对条件恰不成立，故此反例不与上述判据矛盾。

## 145.3 近端点迭代的有限步稳定性

设强预解收敛成立，固定正参数 $\lambda>0$。若 $z_j^0\to z^0$ 强收敛，分别定义近端点迭代
$$
z_j^{k+1}=J_{j,\lambda}z_j^k,\qquad z^{k+1}=J_\lambda z^k .
$$
对于每个固定的非负整数 $k$，有 $z_j^k\to z^k$ 强收敛。证明：由145.1节的估计，归纳得
$$
\|z_j^{k+1}-z^{k+1}\|
\le\|z_j^k-z^k\|+\|J_{j,\lambda}z^k-J_\lambda z^k\|.
$$
右端在归纳假设下趋于零。递推还得
$$
\|z_j^k-z^k\|\le\|z_j^0-z^0\|+
\sum_{i=0}^{k-1}\|J_{j,\lambda}z^i-J_\lambda z^i\|.
$$
每个固定 $k$ 是有限和，所以逐点收敛足够；若 $k=k(j)\to\infty$，和项数量增加，当前假设没有足够的统一误差界，不能直接推出联合极限。例如在实线上，常值关系 $A_jx=1/j$（满射判据直接给极大单调）强预解收敛于零关系 $A=0$；固定尺度 $\lambda>0$，$J_{j,\lambda}z=z-\lambda/j$。从零初值出发固定 $k$ 步误差为 $k\lambda/j$，但取 $k=j$ 时误差恒为 $\lambda>0$。类似地，固定有限次的非扩张预解和反射、加权平均的复合也稳定：由于反射 $2J_{j,\lambda}-I$ 随强收敛输入有相同性质，逐次归纳即可。这里不需要为多个关系构造和的预解或假设其极大单调性。

## 145.4 一致强单调条件下的零点强收敛

令 $A_j$ 均为具有相同常数 $\mu>0$ 的强单调关系，即
$$
\langle x-y,a-b\rangle\ge\mu\|x-y\|^2,\qquad (x,a),(y,b)\in\operatorname{gra}A_j .
$$
各 $A_j$ 的预解具有统一压缩估计。令 $p=J_{j,\lambda}z,q=J_{j,\lambda}w$，$a=(z-p)/\lambda,b=(w-q)/\lambda$，则
$$
(1+\lambda\mu)\|p-q\|^2\le\langle z-w,p-q\rangle\le\|z-w\|\|p-q\|,
$$
所以 Lipschitz 常数不超过 $q_\lambda=1/(1+\lambda\mu)<1$。于是 Banach 不动点定理提供唯一固定点 $u_j$，它正是 $0\in A_j u_j$ 的唯一零点。

若还满足强预解收敛，则对任意两极限图点 $(p,a),(q,b)\in\operatorname{gra}A$，分别选取强恢复图点 $(p_j,a_j),(q_j,b_j)\in\operatorname{gra}A_j$。由 $\langle p_j-q_j,a_j-b_j\rangle\ge\mu\|p_j-q_j\|^2$ 对两端取极限，得 $\langle p-q,a-b\rangle\ge\mu\|p-q\|^2$，故 $A$ 也为 $\mu$-强单调。亦可对两个固定输入的预解压缩估计取极限，得 $J_\lambda$ 具有不超过 $q_\lambda$ 的 Lipschitz 常数。由 Banach 压缩映射原理，极限关系有唯一零点 $u$。比较两个不动点，
$$
\begin{aligned}
\|u_j-u\|&=\|J_{j,\lambda}u_j-J_\lambda u\|\\
&\le q_\lambda\|u_j-u\|+\|J_{j,\lambda}u-J_\lambda u\|,
\end{aligned}
$$
从而
$$
\boxed{\|u_j-u\|\le\frac1{1-q_\lambda}\|J_{j,\lambda}u-J_\lambda u\|\to0.}
$$
统一强单调性保证不动点的范数收敛。如果强单调常数趋零或只知一般极大单调性，零点未必强收敛。例如在 $\mathbb R$ 上 $A_j u=u/j-1/\sqrt j$，每个都极大单调（仿射单调映射且 $I+\lambda A_j$ 满射），其预解为 $(z+\lambda/\sqrt j)/(1+\lambda/j)\to z$，极限关系 $A=0$。但 $A_j$ 的唯一零点为 $\sqrt j$，趋于无穷，而极限关系每一点都是零点。这里强单调常数 $1/j$ 趋于零，说明一致强单调条件不能简单省略。

## 习题

<div data-mb-exercise="ch145-ex01">

证明某个正参数上的强预解收敛、所有正参数上的强预解收敛与图点的强恢复性的等价，推广到强收敛输入。

</div>
<div data-mb-exercise="ch145-ex02">

证明变图的双弱极限与配对上极限判据，说明一个分量强收敛、另一个弱收敛时配对条件成立的原因。

</div>
<div data-mb-exercise="ch145-ex03">

验证 $\ell^2$ 上四次范数次微分的图的弱–弱序列闭性的反例，指出其中不满足的条件。

</div>
<div data-mb-exercise="ch145-ex04">

证明固定迭代步数的近端点算法的强收敛性及误差求和估计，并说明迭代步数同时趋于无穷时的适用限制。

</div>
<div data-mb-exercise="ch145-ex05">

证明一致强单调性下的极限零点强收敛和定量误差上界，并验证强单调常数趋零时的反例。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十五章)
