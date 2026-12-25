# 第一百四十三章 极大单调关系的 Douglas–Rachford 分裂与影子解收敛

前向–后向分裂把一个极大单调关系与一个满足较强光滑条件的映射分开计算。本章允许两个关系都是多值非光滑的；利用坚定预解的反射，建立无需直接计算和关系预解的迭代。其弱收敛分析的难点在于：主迭代点一般不是原包含问题的解，而预解映射未必弱连续，必须另证影子解收敛。

## 143.1 两个反射与单调包含的解

设 $H$ 是实 Hilbert 空间，$A,B:H\rightrightarrows H$ 是极大单调关系，并假设存在 $u$ 及 $a\in Au$ 使 $-a\in Bu$，即
$$
0\in Au+Bu.
$$
这里并不直接假设 $A+B$ 本身极大单调，也无需为它构造预解。取 $\gamma>0$，记第139章的坚定非扩张预解为 $J_A=(I+\gamma A)^{-1}$、$J_B=(I+\gamma B)^{-1}$。由 Minty 定理它们在全空间有定义且单值。若 $J$ 坚定非扩张，则 $R=2J-I$ 非扩张，因为
$$
\|Rx-Ry\|^2=\|x-y\|^2+4\|Jx-Jy\|^2-4\langle Jx-Jy,x-y\rangle\le\|x-y\|^2.
$$
定义
$$
S=R_B R_A,\qquad T=(I+S)/2.
$$
$S$ 非扩张，而 $T$ 坚定非扩张：设 $u=x-y,v=Sx-Sy$，则 $\|(u+v)/2\|^2+\|(u-v)/2\|^2=(\|u\|^2+\|v\|^2)/2\le\|u\|^2$，等价于坚定非扩张。

对任意 $z\in H$，定义两个影子及相应关系值
$$
p=J_Az,\quad q=J_B(2p-z),\qquad
a=(z-p)/\gamma\in Ap,\quad b=(2p-z-q)/\gamma\in Bq.
$$
展开两个反射得 $Tz=z+q-p$，并且 $\gamma(a+b)=p-q$。因此
$$
z\in\operatorname{Fix}T\iff p=q\iff (p,a)\text{ 满足 }a\in Ap,\ -a\in Bp,\ z=p+\gamma a .
$$
反向对任何原问题解及对应分解 $a\in Ap,-a\in Bp$，取 $z=p+\gamma a$，预解公式立即使 $J_Az=p=J_B(2p-z)$，故固定点确实存在。这同时解释了固定点变量为什么可以带有一个非零的对偶偏移量。

## 143.2 松弛迭代的 Fejér 下降

固定 $0<\lambda<2$，从任意 $z_0\in H$ 开始
$$
p_k=J_Az_k,\qquad q_k=J_B(2p_k-z_k),\qquad
z_{k+1}=z_k+\lambda(q_k-p_k).
$$
令 $U=(1-\lambda)I+\lambda T=(1-\lambda/2)I+(\lambda/2)S$。这是两个非扩张映射的凸组合，且不动点集与 $T$ 相同。对任何固定点 $\bar z$，平方范数恒等式给
$$
\begin{aligned}
\|z_{k+1}-\bar z\|^2
&=(1-\lambda/2)\|z_k-\bar z\|^2+(\lambda/2)\|Sz_k-\bar z\|^2\\
&\quad-(\lambda/2)(1-\lambda/2)\|Sz_k-z_k\|^2\\
&\le\|z_k-\bar z\|^2-\lambda(2-\lambda)\|p_k-q_k\|^2 .
\end{aligned}
$$
因为 $Sz-z=2(q-p)$。故序列 Fejér 单调（到每个固定点的距离不增）、$z_k$ 有界，而且
$$
\sum_{k=0}^\infty\|p_k-q_k\|^2\le
\frac{\|z_0-\bar z\|^2}{\lambda(2-\lambda)}.
$$
所以 $p_k-q_k\to0$。另外 $U$ 非扩张给 $\|z_{k+2}-z_{k+1}\|\le\|z_{k+1}-z_k\|$，而 $\|z_{k+1}-z_k\|=\lambda\|p_k-q_k\|$。残差范数因此不增，从求和得末次残差证书
$$
\|p_{N-1}-q_{N-1}\|\le
\frac{\|z_0-\bar z\|}{\sqrt{\lambda(2-\lambda)N}}\quad(N\ge1).
$$
常数 $\lambda$ 用于以上的残差单调推导；若改用变松弛参数，只凭 Fejér 仍能得到加权残差总和，但不自动得到同一末次界。

## 143.3 弱极限及独立的影子极限论证

先证明 $z_k$ 全序列弱收敛到某个固定点。由有界性取一弱收敛子列 $z_{k_j}\rightharpoonup z_*$，其 $I-S$ 残差强趋零。第137章半闭原则使 $Sz_*=z_*$；直接验证可用非扩张性及有界序列：
$$
\|z_{k_j}-Sz_*\|^2\le\|Sz_{k_j}-Sz_*\|^2+o(1)
\le\|z_{k_j}-z_*\|^2+o(1),
$$
利用弱收敛展开左右，得 $\|z_*-Sz_*\|^2\le0$。于是全部弱聚点属于固定点集。Fejér 下降使到任意固定点的距离平方都有极限；若存在两个不同弱聚点 $z_*,z_{**}$，考察
$$
\|z_k-z_*\|^2-\|z_k-z_{**}\|^2
=2\langle z_k,z_{**}-z_*\rangle+\|z_*\|^2-\|z_{**}\|^2 .
$$
沿两个弱子列的极限分别为 $-\|z_*-z_{**}\|^2$ 和 $+\|z_*-z_{**}\|^2$，矛盾。所以弱聚点唯一，有界 Hilbert 序列的弱序列紧性随即给 $z_k\rightharpoonup z_*$。

现在证明 $p_k,q_k$ 弱收敛到 $p_*=J_Az_*$。不能仅把预解连续性用在弱收敛上。记
$$
a_k=(z_k-p_k)/\gamma,\ b_k=(2p_k-z_k-q_k)/\gamma.
$$
由于预解 Lipschitz，$p_k,q_k,a_k,b_k$ 都有界，并且
$$
p_k-q_k\longrightarrow0,\qquad a_k+b_k=(p_k-q_k)/\gamma\longrightarrow0.
$$
从任意影子弱聚点选子列 $p_{k_j}\rightharpoonup p$，则 $q_{k_j}\rightharpoonup p$，$a_{k_j}\rightharpoonup a=(z_*-p)/\gamma$，$b_{k_j}\rightharpoonup-a$。分别把关系点组成积关系 $(A\times B)$ 的图。该积关系在 $H^2$ 上极大单调：单调性逐分量相加，而 $I+\gamma(A\times B)$ 的满射性来自两个预解，故由 Minty 判据极大。

需要的弱图闭性是下列形式：若 $(x_j,y_j)$ 属于极大单调图，$(x_j,y_j)$ 弱收敛到 $(x,y)$，且 $\limsup\langle x_j,y_j\rangle\le\langle x,y\rangle$，则 $(x,y)$ 在图中。证明是对图内任意 $(s,t)$ 展开 $\langle x_j-s,y_j-t\rangle\ge0$，取上极限并使用弱收敛混合项，得 $\langle x-s,y-t\rangle\ge0$，由极大性即得结论。

对本问题，
$$
\langle p_k,a_k\rangle+\langle q_k,b_k\rangle
=\langle p_k-q_k,a_k\rangle+\langle q_k,a_k+b_k\rangle\longrightarrow0,
$$
正好等于弱极限的配对和 $\langle p,a\rangle+\langle p,-a\rangle=0$。因此积关系的上述判据给 $a\in Ap,-a\in Bp$，且 $z_*=p+\gamma a$，故 $p=J_Az_*$。所有影子弱聚点相同，故全序列
$$
p_k\rightharpoonup p_*,\qquad q_k\rightharpoonup p_*,\qquad 0\in Ap_*+Bp_*.
$$
这一步真正利用两个关系的残差相消，不需要任一预解弱-弱连续。

## 143.4 强单调性使影子强收敛

假设 $A$ 为 $\mu$-强单调（$\mu>0$），即对任意图点 $(x,a),(y,b)$ 有 $\langle x-y,a-b\rangle\ge\mu\|x-y\|^2$。原解唯一：若另有解 $p'$ 对应分解 $a'\in Ap',-a'\in Bp'$，两关系单调性相加使 $0\ge\mu\|p'-p_*\|^2$。

令 $a_*=(z_*-p_*)/\gamma$，有 $a_*\in Ap_*,-a_*\in Bp_*$。强单调性与 $B$ 单调性相加，得到
$$
\begin{aligned}
\mu\|p_k-p_*\|^2
&\le\langle p_k-p_*,a_k-a_*\rangle+\langle q_k-p_*,b_k+a_*\rangle\\
&=\langle p_k-q_k,a_k-a_*\rangle+\langle q_k-p_*,a_k+b_k\rangle\longrightarrow0.
\end{aligned}
$$
因残差强趋零且其余量有界。故 $p_k\to p_*$ 强收敛，$q_k-p_k\to0$ 再给 $q_k\to p_*$。若 $B$ 强单调，交换不等式中强单调项的位置同样成立。此结论只保证影子强收敛，没有自动把含有对偶偏移的 $z_k$ 升级为强收敛。

## 习题

<div data-mb-exercise="ch143-ex01">

证明坚定预解的反射非扩张且两次反射的平均坚定非扩张；建立固定点与原解及其分解的一一关系。

</div>
<div data-mb-exercise="ch143-ex02">

对常数松弛 $0<\lambda<2$ 推导 Fejér 下降、残差平方和、残差单调性及末次上界。

</div>
<div data-mb-exercise="ch143-ex03">

从半闭性及 Fejér 性证明全序列 $z_k$ 弱收敛，明确弱聚点唯一的论证。

</div>
<div data-mb-exercise="ch143-ex04">

证明有配对上极限条件的极大单调图弱闭性，应用于积关系得到两个影子序列弱收敛。

</div>
<div data-mb-exercise="ch143-ex05">

若其中一关系强单调，证明原解唯一且两个影子强收敛；说明该论证没有证明 $z_k$ 强收敛。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十三章)
