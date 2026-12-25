# 第一百四十章 Yosida 正则化与近端点算法的强弱收敛

极大单调预解既可将多值或非连续关系转化为连续映射，也可构造稳定的迭代。先以预解定义单值的 Yosida 近似，辨认其在原定义域上的极限；之后证明由预解重复迭代的近端点算法为何能逼近关系的零点，并在强单调条件下给出距离收缩率。其中小预解参数使近似算子更接近原来的图，而固定正预解参数则把单调性转化为稳定更新；两种用途需要分别考察。

## 140.1 Yosida 近似及图的一侧逼近

设 $A$ 为实 Hilbert 空间 $H$ 中的极大单调关系。对 $\lambda>0$，令
$$
J_\lambda=(I+\lambda A)^{-1},\qquad A_\lambda=\lambda^{-1}(I-J_\lambda).
$$
由第139章，$A_\lambda$ 是全空间单值映射，且
$$
A_\lambda x\in A(J_\lambda x),\qquad J_\lambda x=x-\lambda A_\lambda x .
$$
补预解的坚定非扩张性给
$$
\langle A_\lambda x-A_\lambda y,x-y\rangle
\ge\lambda\|A_\lambda x-A_\lambda y\|^2.
$$
所以 $A_\lambda$ 单调，并由 Cauchy–Schwarz 为 $1/\lambda$-Lipschitz。上式是 $\lambda$-余强制性（cocoercivity），强于单调及一个单独的 Lipschitz 界。

值集 $Ax$ 若非空，则为闭凸集：极大性将 $a\in Ax$ 刻画为半空间族
$$
\langle x-y,a-b\rangle\ge0,\qquad (y,b)\in\operatorname{gra} A
$$
的交。因此存在唯一最小范数元 $A^0x=P_{Ax}0$。

对 $x\in\operatorname{dom}A$ 及任意 $a\in Ax$，应用图两点 $(J_\lambda x,A_\lambda x)$、$(x,a)$ 的单调性，
$$
0\le\langle-\lambda A_\lambda x,A_\lambda x-a\rangle
=\lambda(\langle A_\lambda x,a\rangle-\|A_\lambda x\|^2).
$$
于是 $\|A_\lambda x\|\le\|a\|$，特别 $\|A_\lambda x\|\le\|A^0x\|$，且 $J_\lambda x\to x$ 强收敛。

## 140.2 强弱图闭性与最小范数极限

对极大单调图，若 $x_n\to x$ 强、$a_n\rightharpoonup a$ 弱、$a_n\in Ax_n$，则对所有图点 $(y,b)$，
$$
\langle x_n-y,a_n-b\rangle\ge0.
$$
弱收敛列有界，故取极限得到 $\langle x-y,a-b\rangle\ge0$。极大性强迫 $a\in Ax$。同样，如果 $x_n\rightharpoonup x$、$a_n\to a$ 强，也可以取极限并推出图归属。两变量仅弱收敛时，乘积配对不一般连续，不能直接套用这条闭性。

固定 $x\in\operatorname{dom} A$。沿任意 $\lambda_n\downarrow0$，向量 $A_{\lambda_n}x$ 有界，故存在弱收敛子列，其极限 $a$ 由第一节及强弱图闭性属于 $Ax$，并由弱下半连续性
$$
\|a\|\le\liminf\|A_{\lambda_n}x\|\le\|A^0x\|.
$$
因此 $a=A^0x$。沿该子列，范数因同一上界及弱下半连续性趋于 $\|A^0x\|$；Hilbert 弱收敛加范数收敛推出强收敛。任意降零序列都有如此子列，因此若整体不强收敛可选取距离始终大于正数的子列反证。故
$$
\boxed{A_\lambda x\longrightarrow A^0x\quad\text{强收敛，}\ \lambda\downarrow0.}
$$
若 $x\notin\operatorname{dom}A$，则 $\|A_\lambda x\|\to+\infty$：否则有 $\lambda_n\downarrow0$ 使其有界，导致 $J_{\lambda_n}x=x-\lambda_nA_{\lambda_n}x\to x$，且沿弱收敛子列得到 $a\in Ax$，矛盾。该结论说的是原定义域，而不是其闭包。

## 140.3 近端点迭代与距离预算

假设零点集合 $Z=A^{-1}(0)$ 非空。给定步长 $\lambda_k>0$，实施
$$
x_{k+1}=J_{\lambda_k}x_k,\qquad
a_{k+1}=\frac{x_k-x_{k+1}}{\lambda_k}\in Ax_{k+1}.
$$
对任意 $z\in Z$，由坚定非扩张预解的不动点性质，
$$
\|x_{k+1}-z\|^2+\|x_{k+1}-x_k\|^2\le\|x_k-z\|^2 .
$$
因此到每个零点距离非递增，序列有界，且
$$
\sum_{k=0}^\infty\|x_{k+1}-x_k\|^2\le\|x_0-z\|^2.
$$
这称 Fejér 单调性及平方位移预算。若 $\inf_k\lambda_k=\lambda_*>0$，则还有 $\sum_k\|a_{k+1}\|^2\le\|x_0-z\|^2/\lambda_*^2$，所以 $a_{k+1}\to0$ 强。

任意弱聚点 $w$ 取子列 $x_{k_j}\rightharpoonup w$。位移趋零给 $x_{k_j+1}\rightharpoonup w$，而 $a_{k_j+1}\to0$ 强，故由弱强图闭性，$0\in Aw$，即 $w\in Z$。各距离 $\|x_k-z\|$ 有极限。若有两个弱聚点 $w,v\in Z$，考虑
$$
\|x_k-w\|^2-\|x_k-v\|^2
=2\langle x_k,v-w\rangle+\|w\|^2-\|v\|^2 .
$$
左边有极限，沿分别弱趋向 $w$ 与 $v$ 的子列，右边极限分别为 $-\|w-v\|^2$ 与 $\|w-v\|^2$，故 $w=v$。有界列任意子列有弱收敛子列（Hilbert 自反空间的弱序列紧性），且弱聚点唯一，因此全序列弱收敛到某 $z_*\in Z$。

此结论不声称全序列强收敛，也不一定收敛到初值在 $Z$ 上的投影；欲指定这个零点，可使用第138章的锚定方法或增加额外假设。

## 140.4 残差上界与强单调情形

由平方残差预算，取任意 $N\ge1$，
$$
\min_{0\le k<N}\|a_{k+1}\|\le
\frac{\|x_0-z\|}{\lambda_*\sqrt N}.
$$
若步长恒定 $\lambda$，由 $x_{k+1}=J_\lambda x_k$ 的非扩张性，
$$
\|x_{k+2}-x_{k+1}\|\le\|x_{k+1}-x_k\|,
$$
所以残差范数逐步不增，平方和界还给末次残差 $\|a_N\|\le\|x_0-z\|/(\lambda\sqrt N)$。进一步 $\|a_N\|=o(N^{-1/2})$：对平方值非增且可和的数列，$N$ 乘末项至多两倍于从 $\lfloor N/2\rfloor$ 到末项的部分和，该尾和趋零。

若 $A$ 是 $\mu$-强单调（$\mu>0$），即
$$
\langle x-y,a-b\rangle\ge\mu\|x-y\|^2\qquad ((x,a),(y,b)\in\operatorname{gra} A),
$$
记 $p=J_\lambda u,q=J_\lambda v$，由图点配对，
$$
\langle p-q,u-v\rangle\ge(1+\lambda\mu)\|p-q\|^2,\qquad
\|J_\lambda u-J_\lambda v\|\le(1+\lambda\mu)^{-1}\|u-v\|.
$$
于是固定任一 $\lambda>0$，全空间压缩映射定理给唯一不动点，故 $Z$ 自动为单点 $\{z_*\}$。变量步长的距离界为
$$
\|x_N-z_*\|\le\|x_0-z_*\|\prod_{k=0}^{N-1}(1+\mu\lambda_k)^{-1}.
$$
若 $\lambda_k\ge\lambda_*>0$，得到明确几何率。原本的仅单调理论则不存在这样的正强单调常数，故不应同样报告几何率。

## 140.5 例：标量绝对值与法锥

在 $H=\mathbb R$，定义 $Ax=\{1\}$ 当 $x>0$，$Ax=\{-1\}$ 当 $x<0$，$A0=[-1,1]$。图显然单调。解 $y=x+\lambda a$ 等价于
$$
J_\lambda y=\operatorname{sgn}(y)\max(|y|-\lambda,0),\qquad
A_\lambda y=\frac{\operatorname{sgn}(y)\min(|y|,\lambda)}{\lambda},
$$
其中 $\operatorname{sgn}(0)=0$。直接代回各区间即可验证满射，故 $A$ 极大单调。Yosida 近似在原点附近为线性斜率 $1/\lambda$，两端则为常数，极限取 $A0$ 的最小范数元零；近端迭代的绝对值满足 $|x_{k+1}|=\max(|x_k|-\lambda,0)$（固定步长时有限步到达）。

对闭凸集 $C$ 的法锥，$J_\lambda=P_C$，所以 $A_\lambda(x)=(x-P_Cx)/\lambda$。若 $x\in C$，恒为零；若 $x\notin C$，因 $C$ 闭，距离严格正，范数随 $\lambda\downarrow0$ 发散，吻合第二节的定义域判别。

## 习题

<div data-mb-exercise="ch140-ex01">

从预解坚定非扩张证明 Yosida 映射的余强制性、Lipschitz 性及与原图的关联，再证明原定义域上的范数上界。

</div>
<div data-mb-exercise="ch140-ex02">

证明极大单调图的强弱及弱强序列闭性，并用其证明 Yosida 近似强收敛至最小范数元、定义域外范数发散。

</div>
<div data-mb-exercise="ch140-ex03">

推导变步长近端点迭代的 Fejér 平方位移预算，在步长正下界下证明全序列弱收敛。

</div>
<div data-mb-exercise="ch140-ex04">

证明最好残差的平方根次数倒数上界，以及固定步长时末次残差的同阶界和小量改进。

</div>
<div data-mb-exercise="ch140-ex05">

证明强单调关系预解收缩及近端点迭代乘积收敛率；另对本章绝对值关系写出显式 Yosida 近似及固定步长迭代的步数。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十章)
