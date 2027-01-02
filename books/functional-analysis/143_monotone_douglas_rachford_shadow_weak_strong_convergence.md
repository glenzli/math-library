# 第一百四十三章 极大单调关系的 Douglas–Rachford 分裂与影子解收敛

前向–后向分裂分别求取一个极大单调关系的预解与一个余强制映射的值。本章考虑两个可能多值的极大单调关系；利用坚定非扩张预解的反射映射，建立无须直接计算和关系预解的迭代。弱收敛分析中须注意：主迭代点不必为原包含式的解，而预解映射未必弱连续，故需独立证明影子序列的弱收敛性。

## 143.1 反射预解与单调包含式的解

设 $H$ 是实 Hilbert 空间，$A,B:H\rightrightarrows H$ 是极大单调关系，并假设存在 $u$ 及 $a\in Au$ 使 $-a\in Bu$，即
$$
0\in Au+Bu.
$$
这里不假设 $A+B$ 本身极大单调，也无须构造和关系的预解。取 $\gamma>0$，记坚定非扩张预解为 $J_A=(I+\gamma A)^{-1}$、$J_B=(I+\gamma B)^{-1}$。由 Minty 定理它们在全空间定义且单值。若 $J$ 坚定非扩张，则 $R=2J-I$ 非扩张，因为
$$
\|Rx-Ry\|^2=\|x-y\|^2+4\|Jx-Jy\|^2-4\langle Jx-Jy,x-y\rangle\le\|x-y\|^2.
$$
定义
$$
S=R_B R_A,\qquad T=(I+S)/2.
$$
$S$ 非扩张，而 $T$ 为坚定非扩张映射。令 $u=x-y,v=Sx-Sy$，则 $\|(u+v)/2\|^2+\|(u-v)/2\|^2=(\|u\|^2+\|v\|^2)/2\le\|u\|^2$，等价于坚定非扩张。

对任意 $z\in H$，定义两个影子点及相应关系值
$$
p=J_Az,\quad q=J_B(2p-z),\qquad
a=(z-p)/\gamma\in Ap,\quad b=(2p-z-q)/\gamma\in Bq.
$$
展开反射映射得 $Tz=z+q-p$，并且 $\gamma(a+b)=p-q$。因此
$$
z\in\operatorname{Fix}T\iff p=q\iff (p,a)\text{ 满足 }a\in Ap,\ -a\in Bp,\ z=p+\gamma a .
$$
反之，对原包含式任意一个解及对应分解 $a\in Ap,-a\in Bp$，取 $z=p+\gamma a$，由预解公式得 $J_Az=p=J_B(2p-z)$，故不动点存在。因此不动点变量可与原解相差非零的对偶偏移量。

## 143.2 松弛迭代的 Fejér 下降

固定 $0<\lambda<2$，从任意 $z_0\in H$ 出发，定义
$$
p_k=J_Az_k,\qquad q_k=J_B(2p_k-z_k),\qquad
z_{k+1}=z_k+\lambda(q_k-p_k).
$$
令 $U=(1-\lambda)I+\lambda T=(1-\lambda/2)I+(\lambda/2)S$。由于该映射是两个非扩张映射的凸组合，故非扩张，且不动点集与 $T$ 相同。对任何固定点 $\bar z$，由凸组合的平方范数恒等式得
$$
\begin{aligned}
\|z_{k+1}-\bar z\|^2
&=(1-\lambda/2)\|z_k-\bar z\|^2+(\lambda/2)\|Sz_k-\bar z\|^2\\
&\quad-(\lambda/2)(1-\lambda/2)\|Sz_k-z_k\|^2\\
&\le\|z_k-\bar z\|^2-\lambda(2-\lambda)\|p_k-q_k\|^2 .
\end{aligned}
$$
因为 $Sz-z=2(q-p)$。故序列具有 Fejér 单调性（到每个固定点的距离不增）、$z_k$ 有界，而且
$$
\sum_{k=0}^\infty\|p_k-q_k\|^2\le
\frac{\|z_0-\bar z\|^2}{\lambda(2-\lambda)}.
$$
所以 $p_k-q_k\to0$。由 $U$ 的非扩张性得 $\|z_{k+2}-z_{k+1}\|\le\|z_{k+1}-z_k\|$，而 $\|z_{k+1}-z_k\|=\lambda\|p_k-q_k\|$。故残差范数单调非增，由平方和估计得末项残差估计
$$
\|p_{N-1}-q_{N-1}\|\le
\frac{\|z_0-\bar z\|}{\sqrt{\lambda(2-\lambda)N}}\quad(N\ge1).
$$
上述固定参数证明通过相邻位移得到残差的单调性。对变松弛参数 $0\le\lambda_k\le2$，将迭代写为 $z_{k+1}=(1-\lambda_k/2)z_k+(\lambda_k/2)Sz_k$，由第138章 Mann 迭代的残差单调性，$\|z_k-Sz_k\|=2\|p_k-q_k\|$ 仍单调非增；同一 Fejér 下降计算得 $\sum_{k<N}\lambda_k(2-\lambda_k)\|p_k-q_k\|^2\le\|z_0-\bar z\|^2$。只要 $\sum_{k<N}\lambda_k(2-\lambda_k)>0$，可得末项估计 $\|p_{N-1}-q_{N-1}\|\le\|z_0-\bar z\|/\sqrt{\sum_{k<N}\lambda_k(2-\lambda_k)}$。若参数固定或一致远离两个端点，便得到 $O(N^{-1/2})$ 上界；一般变参数情形不能将加权和直接替换为固定系数乘以 $N$。下文仍研究固定参数。

## 143.3 主序列及影子序列的弱收敛

先证明 $z_k$ 整个序列弱收敛于某个固定点。由有界性取任一弱收敛子列 $z_{k_j}\rightharpoonup z_*$，其 $I-S$ 残差强趋零。第137章半闭性原则表明 $Sz_*=z_*$；亦可由非扩张性及序列有界性直接验证：
$$
\|z_{k_j}-Sz_*\|^2\le\|Sz_{k_j}-Sz_*\|^2+o(1)
\le\|z_{k_j}-z_*\|^2+o(1),
$$
展开两端的平方范数并取弱极限，得 $\|z_*-Sz_*\|^2\le0$。于是所有弱子列极限属于固定点集。由 Fejér 单调性知迭代点到任意固定点的距离平方均有极限；若存在两个不同弱子列极限 $z_*,z_{**}$，考察
$$
\|z_k-z_*\|^2-\|z_k-z_{**}\|^2
=2\langle z_k,z_{**}-z_*\rangle+\|z_*\|^2-\|z_{**}\|^2 .
$$
沿两个弱收敛子列取极限，平方距离差的极限分别为 $-\|z_*-z_{**}\|^2$ 与 $+\|z_*-z_{**}\|^2$，而全列极限唯一，故 $z_*=z_{**}$。由序列有界性，确有弱子列极限；若全列不弱收敛于此唯一极限，可取位于其某一弱邻域外的子列，再由有界性得弱收敛子列，与全部弱子列极限唯一相矛盾。因此 $z_k\rightharpoonup z_*$。

以下证明 $p_k,q_k$ 弱收敛于 $p_*=J_Az_*$。预解的范数连续性并不蕴含弱连续性。记
$$
a_k=(z_k-p_k)/\gamma,\ b_k=(2p_k-z_k-q_k)/\gamma.
$$
由于预解为 Lipschitz 映射，$p_k,q_k,a_k,b_k$ 都有界，并且
$$
p_k-q_k\longrightarrow0,\qquad a_k+b_k=(p_k-q_k)/\gamma\longrightarrow0.
$$
任取 $p_k$ 的弱收敛子列 $p_{k_j}\rightharpoonup p$（由有界性存在）。由残差关系及主序列弱收敛，$q_{k_j}\rightharpoonup p$、$a_{k_j}\rightharpoonup a=(z_*-p)/\gamma$、$b_{k_j}\rightharpoonup-a$。令 $H^2$ 取通常的积 Hilbert 内积 $\langle(x_1,x_2),(y_1,y_2)\rangle=\langle x_1,y_1\rangle+\langle x_2,y_2\rangle$。则 $( (p_k,q_k),(a_k,b_k))\in\operatorname{gra}(A\times B)$。积关系的单调性由各分量单调性相加得到；对于任意 $(u,v)\in H^2$，取 $x=J_Au$、$y=J_Bv$，便得 $(u,v)\in(x,y)+\gamma(A\times B)(x,y)$，故由 Minty 判据 极大单调。

以下证明带配对上极限条件的弱–弱图闭性判据：设 $(x_j,y_j)\in\operatorname{gra}C$，其中 $C$ 为实 Hilbert 空间上的极大单调关系，且 $x_j\rightharpoonup x$、$y_j\rightharpoonup y$、$\limsup_j\langle x_j,y_j\rangle\le\langle x,y\rangle$。对任意 $(s,t)\in\operatorname{gra}C$，由单调性有 $0\le\langle x_j-s,y_j-t\rangle=\langle x_j,y_j\rangle-\langle x_j,t\rangle-\langle s,y_j\rangle+\langle s,t\rangle$。后面三项有确定极限，故取上极限并用假设得 $0\le\langle x-s,y-t\rangle$。由极大性判据，$(x,y)\in\operatorname{gra}C$。注意上极限条件不可由两个变量的弱收敛单独推出。

对本问题，
$$
\langle p_k,a_k\rangle+\langle q_k,b_k\rangle
=\langle p_k-q_k,a_k\rangle+\langle q_k,a_k+b_k\rangle\longrightarrow0,
$$
等于弱极限的配对和 $\langle p,a\rangle+\langle p,-a\rangle=0$。因此积关系的上述判据得 $a\in Ap,-a\in Bp$，且 $z_*=p+\gamma a$，故 $p=J_Az_*$。影子序列的所有弱子列极限相同，故整个序列满足
$$
p_k\rightharpoonup p_*,\qquad q_k\rightharpoonup p_*,\qquad 0\in Ap_*+Bp_*.
$$
此论证利用了两个关系的残差相消，无须假设预解关于弱拓扑连续。

## 143.4 强单调条件下影子序列的强收敛

假设 $A$ 为 $\mu$-强单调（$\mu>0$），即对任意图点 $(x,a),(y,b)$ 有 $\langle x-y,a-b\rangle\ge\mu\|x-y\|^2$。原包含式的解唯一：若另有解 $p'$ 及相应分解 $a'\in Ap',-a'\in Bp'$，两关系的单调性不等式相加得 $0\ge\mu\|p'-p_*\|^2$。

令 $a_*=(z_*-p_*)/\gamma$，有 $a_*\in Ap_*,-a_*\in Bp_*$。强单调性与 $B$ 单调性相加，得到
$$
\begin{aligned}
\mu\|p_k-p_*\|^2
&\le\langle p_k-p_*,a_k-a_*\rangle+\langle q_k-p_*,b_k+a_*\rangle\\
&=\langle p_k-q_k,a_k-a_*\rangle+\langle q_k-p_*,a_k+b_k\rangle\longrightarrow0.
\end{aligned}
$$
右端两项均由残差的范数趋零及其余因子的范数有界性而趋零，故 $\mu\|p_k-p_*\|^2\to0$，即 $p_k\to p_*$ 于范数；又因 $q_k-p_k\to0$，得 $q_k\to p_*$。若 $B$ 为强单调，则同一右端控制 $\mu\|q_k-p_*\|^2$，故先证 $q_k\to p_*$，再由一致性残差得 $p_k\to p_*$。以上只保证两个影子序列强收敛；主变量满足 $z_k=p_k+\gamma a_k$，仅知 $a_k$ 弱收敛至 $a_*$，不能由影子的强收敛直接推出主变量的强收敛。

## 习题

<div data-mb-exercise="ch143-ex01">

证明坚定非扩张预解的反射非扩张且两反射映射复合与恒等映射的平均具有坚定非扩张性；建立固定点与原解及指定关系值分解的双射。

</div>
<div data-mb-exercise="ch143-ex02">

对常数松弛 $0<\lambda<2$ 推导 Fejér 下降、残差平方和、残差单调性及末次上界。

</div>
<div data-mb-exercise="ch143-ex03">

由半闭性及 Fejér 单调性证明全序列 $z_k$ 弱收敛性及弱子列极限的唯一性。

</div>
<div data-mb-exercise="ch143-ex04">

证明带配对上极限条件的极大单调图弱闭性，应用于积关系得到两个影子序列弱收敛。

</div>
<div data-mb-exercise="ch143-ex05">

若其中一关系强单调，证明原解唯一且两个影子强收敛；说明该论证没有证明 $z_k$ 强收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十三章)
