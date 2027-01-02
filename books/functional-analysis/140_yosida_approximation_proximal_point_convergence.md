# 第一百四十章 Yosida 正则化与近端点算法的弱收敛和强收敛

极大单调预解既可用于正则化多值关系，又可构造不动点迭代。本章先由预解定义单值的 Yosida 近似，确定其在原定义域上的极限；再证明近端点算法的收敛性，并在强单调条件下给出收敛速率的估计。应区分参数趋零的正则化过程与固定或变步长的近端点迭代。

## 140.1 Yosida 近似的基本性质

设 $A$ 为实 Hilbert 空间 $H$ 中的极大单调关系。对 $\lambda>0$，令
$$
J_\lambda=(I+\lambda A)^{-1},\qquad A_\lambda=\lambda^{-1}(I-J_\lambda).
$$
由第139章，$A_\lambda$ 是整个空间上的单值映射，且
$$
A_\lambda x\in A(J_\lambda x),\qquad J_\lambda x=x-\lambda A_\lambda x .
$$
由预解补映射的坚定非扩张性得
$$
\langle A_\lambda x-A_\lambda y,x-y\rangle
\ge\lambda\|A_\lambda x-A_\lambda y\|^2.
$$
所以 $A_\lambda$ 单调，并由 Cauchy–Schwarz 不等式知其为 $1/\lambda$-Lipschitz。上述不等式称为 $\lambda$-余强制性（cocoercivity），较单调性与 Lipschitz 连续性更强。

非空值集 $Ax$ 为闭凸集：由极大性，条件 $a\in Ax$ 可表示为满足半空间族
$$
\langle x-y,a-b\rangle\ge0,\qquad (y,b)\in\operatorname{gra} A
$$
的全部不等式的点组成的集合。因此存在唯一最小范数元 $A^0x=P_{Ax}0$。

对 $x\in\operatorname{dom}A$ 及任意 $a\in Ax$，应用两个图点 $(J_\lambda x,A_\lambda x)$、$(x,a)$ 的单调性，
$$
0\le\langle-\lambda A_\lambda x,A_\lambda x-a\rangle
=\lambda(\langle A_\lambda x,a\rangle-\|A_\lambda x\|^2).
$$
于是 $\|A_\lambda x\|\le\|a\|$，特别地， $\|A_\lambda x\|\le\|A^0x\|$，且 $J_\lambda x\to x$ 于范数。

## 140.2 强弱图闭性与最小范数极限

对于极大单调图，若 $x_n\to x$ 强、$a_n\rightharpoonup a$ 弱、$a_n\in Ax_n$，则对所有图点 $(y,b)$，
$$
\langle x_n-y,a_n-b\rangle\ge0.
$$
弱收敛列有界，因此 $\langle x_n-y,a_n-b\rangle=\langle x_n-x,a_n-b\rangle+\langle x-y,a_n-b\rangle\to\langle x-y,a-b\rangle$。由极大性知 $a\in Ax$。若 $x_n\rightharpoonup x$、$a_n\to a$ 强收敛，则对称地拆出 $\langle x_n-y,a_n-a\rangle$，同样得图归属。两变量仅弱收敛时不能直接取内积极限，而且极大单调图确实未必弱–弱序列闭：在实 $\ell^2$ 上令 $A(x)=\|x\|x$。由 Cauchy–Schwarz，$\langle x-y,Ax-Ay\rangle\ge(\|x\|+\|y\|)(\|x\|-\|y\|)^2\ge0$；对任意 $u\ne0$ 及 $\lambda>0$，唯一 $r>0$ 满足 $r+\lambda r^2=\|u\|$，取 $x=ru/\|u\|$ 即有 $x+\lambda Ax=u$，零输入取零。由 Minty 判据，$A$ 极大单调。但 $x_n=e_1+e_n$（$n\ge2$）弱收敛于 $e_1$，$Ax_n=\sqrt2(e_1+e_n)$ 弱收敛于 $\sqrt2e_1\ne Ae_1$。

固定 $x\in\operatorname{dom} A$。对于任意 $\lambda_n\downarrow0$，向量 $A_{\lambda_n}x$ 有界，故存在弱收敛子列，其极限 $a$ 由140.1节及强弱图闭性属于 $Ax$，并由弱下半连续性
$$
\|a\|\le\liminf\|A_{\lambda_n}x\|\le\|A^0x\|.
$$
因此由最小范数元的唯一性知 $a=A^0x$。对所选弱收敛子列，利用 $\|A_{\lambda_n}x\|\le\|A^0x\|$ 与该子列的范数弱下半连续性，得到范数收敛于 $\|A^0x\|$。由 Hilbert 空间范数平方展开，弱收敛加范数收敛蕴含强收敛。对任意 $\lambda_n\to0$ 的正参数序列（不要求单调）均可作此抽取。若近似族不强收敛于 $A^0x$，存在正参数序列趋于零且对应向量与 $A^0x$ 的距离有共同正下界，与其可提取强收敛于 $A^0x$ 的子列矛盾，故
$$
\boxed{A_\lambda x\longrightarrow A^0x\quad\text{强收敛，}\ \lambda\downarrow0.}
$$
若 $x\notin\operatorname{dom}A$，则 $\|A_\lambda x\|\to+\infty$：否则有 $\lambda_n\downarrow0$ 使其有界，此时 $J_{\lambda_n}x=x-\lambda_nA_{\lambda_n}x\to x$，而沿弱收敛子列由图闭性得到 $a\in Ax$，矛盾。结论涉及原定义域，而非其闭包。

## 140.3 近端点迭代的 Fejér 单调性与弱收敛

假设零点集合 $Z=A^{-1}(0)$ 非空。给定步长 $\lambda_k>0$，定义近端点迭代
$$
x_{k+1}=J_{\lambda_k}x_k,\qquad
a_{k+1}=\frac{x_k-x_{k+1}}{\lambda_k}\in Ax_{k+1}.
$$
对任意 $z\in Z$，由预解的坚定非扩张性及不动点性质，
$$
\|x_{k+1}-z\|^2+\|x_{k+1}-x_k\|^2\le\|x_k-z\|^2 .
$$
因此迭代点到每个零点的距离非递增，序列有界，且
$$
\sum_{k=0}^\infty\|x_{k+1}-x_k\|^2\le\|x_0-z\|^2.
$$
这给出 Fejér 单调性及平方位移的可和性估计。若 $\inf_k\lambda_k=\lambda_*>0$，则还有 $\sum_k\|a_{k+1}\|^2\le\|x_0-z\|^2/\lambda_*^2$，所以 $a_{k+1}\to0$ 强。

对任一弱子列极限 $w$，取对应子列 $x_{k_j}\rightharpoonup w$。由位移趋零知 $x_{k_j+1}\rightharpoonup w$，而 $a_{k_j+1}\to0$ 强，故由弱强图闭性，$0\in Aw$，即 $w\in Z$。各迭代点的距离 $\|x_k-z\|$ 有极限。若有两个弱聚点 $w,v\in Z$，考虑
$$
\|x_k-w\|^2-\|x_k-v\|^2
=2\langle x_k,v-w\rangle+\|w\|^2-\|v\|^2 .
$$
左边有极限，沿分别弱收敛于 $w$ 与 $v$ 的子列，右边极限分别为 $-\|w-v\|^2$ 与 $\|w-v\|^2$，故 $w=v$。有界列任意子列有弱收敛子列（Hilbert 空间的弱序列紧性），且弱聚点唯一，因此整个序列弱收敛于某 $z_*\in Z$。

以上一般只得到弱收敛，并不确定弱极限是否为某个给定锚点在 $Z$ 上的投影。若要得到该投影，可固定一个参数 $\lambda>0$，取 $T=J_\lambda:H\to H$（非扩张且 $\operatorname{Fix}(T)=Z$），并以给定锚点 $a\in H$ 应用第138章特定权重的 Halpern 迭代，则显式锚定序列强收敛于 $P_Za$；这不是未加锚定的变参数近端点算法本身的结论。

## 140.4 残差上界与强单调情形

由残差平方和估计，取任意 $N\ge1$，
$$
\min_{0\le k<N}\|a_{k+1}\|\le
\frac{\|x_0-z\|}{\lambda_*\sqrt N}.
$$
若步长恒定 $\lambda$，由 $x_{k+1}=J_\lambda x_k$ 的非扩张性，
$$
\|x_{k+2}-x_{k+1}\|\le\|x_{k+1}-x_k\|,
$$
故 $\|a_k\|$（$k\ge1$）单调非增，由前 $N$ 项平方和估计得 $\|a_N\|\le\|x_0-z\|/(\lambda\sqrt N)$。进一步令 $b_k=\|a_k\|^2$，则 $\sum_{k\ge1} b_k<\infty$，且 $b_k$ 单调非增。对 $N\ge2$，$(N-\lfloor N/2\rfloor)b_N\le\sum_{k=\lfloor N/2\rfloor+1}^{N}b_k$，右端趋于零，且 $N-\lfloor N/2\rfloor\ge N/2$，故 $Nb_N\to0$，即 $\|a_N\|=o(N^{-1/2})$。

若 $A$ 是 $\mu$-强单调（$\mu>0$），即
$$
\langle x-y,a-b\rangle\ge\mu\|x-y\|^2\qquad ((x,a),(y,b)\in\operatorname{gra} A),
$$
记 $p=J_\lambda u,q=J_\lambda v$，由两个图点的强单调性得
$$
\langle p-q,u-v\rangle\ge(1+\lambda\mu)\|p-q\|^2,\qquad
\|J_\lambda u-J_\lambda v\|\le(1+\lambda\mu)^{-1}\|u-v\|.
$$
于是固定任一 $\lambda>0$，在完备空间上应用 Banach 压缩映射原理得唯一不动点，故 $Z$ 为单点集 $\{z_*\}$。变量步长的距离界为
$$
\|x_N-z_*\|\le\|x_0-z_*\|\prod_{k=0}^{N-1}(1+\mu\lambda_k)^{-1}.
$$
当 $\lambda_k\ge\lambda_*>0$ 时，乘积至多 $(1+\mu\lambda_*)^{-N}$，给出几何收敛率。更一般地，若 $\sum_k\log(1+\mu\lambda_k)=+\infty$，该乘积趋于零。若 $\sum_k\lambda_k=+\infty$，这一条件必成立：若有无穷多个 $\lambda_k\ge1/\mu$，对应对数项至少 $\log 2$；否则最终 $\mu\lambda_k<1$，且 $\log(1+\mu\lambda_k)\ge\mu\lambda_k/2$。反之 $\log(1+\mu\lambda_k)\le\mu\lambda_k$，故两级数同时收敛或发散。不能仅由任意正步长推出收敛，例如 $A=\mu I$、$x_0\ne0$ 且 $\sum_k\lambda_k<\infty$ 时，乘积公式取等号并有正极限，迭代并不趋于零。

## 140.5 绝对值次微分与法锥关系的预解

在 $H=\mathbb R$，定义 $Ax=\{1\}$ 当 $x>0$，$Ax=\{-1\}$ 当 $x<0$，$A0=[-1,1]$。该图按实数的大小关系为单调图。求解 $y=x+\lambda a$ 等价于
$$
J_\lambda y=\operatorname{sgn}(y)\max(|y|-\lambda,0),\qquad
A_\lambda y=\frac{\operatorname{sgn}(y)\min(|y|,\lambda)}{\lambda},
$$
其中 $\operatorname{sgn}(0)=0$。按 $y>\lambda$、$y<-\lambda$ 及 $|y|\le\lambda$ 三种情形分别取 $(x,a)=(y-\lambda,1),(y+\lambda,-1),(0,y/\lambda)$，可见 $y=x+\lambda a$ 且 $a\in Ax$，故满射性成立，$A$ 极大单调。Yosida 近似在 $|y|\le\lambda$ 上为 $y/\lambda$，在其外为 $\operatorname{sgn}(y)$，故在零点的近似值恒为零，等于 $A0$ 的最小范数元。固定步长时 $|x_N|=\max(|x_0|-N\lambda,0)$（由递推归纳得），故至多且恰需 $\lceil|x_0|/\lambda\rceil$ 步到达零点，允许初值为零时迭代次数为零。

对闭凸集 $C$ 的法锥，$J_\lambda=P_C$，所以 $A_\lambda(x)=(x-P_Cx)/\lambda$。若 $x\in C$，该近似恒为零；若 $x\notin C$，因 $C$ 闭，距离为正，范数随 $\lambda\downarrow0$ 发散，符合140.2节的定义域判别。

## 习题

<div data-mb-exercise="ch140-ex01">

从预解坚定非扩张证明 Yosida 映射的余强制性、Lipschitz 性及其图关系，再证明原定义域上的范数上界。

</div>
<div data-mb-exercise="ch140-ex02">

证明极大单调图的强弱及弱强序列闭性，并用其证明 Yosida 近似强收敛至最小范数元、定义域外范数发散。

</div>
<div data-mb-exercise="ch140-ex03">

推导变步长近端点迭代的 Fejér 平方位移可和性估计，在步长具有正下界的条件下证明全序列弱收敛。

</div>
<div data-mb-exercise="ch140-ex04">

证明最小残差的逆平方根收敛界，以及固定步长下末项残差的同阶界与小量估计。

</div>
<div data-mb-exercise="ch140-ex05">

证明强单调关系预解收缩及近端点迭代乘积收敛率；另对本章绝对值关系写出显式 Yosida 近似及固定步长迭代的步数。

</div>

[本章习题解答](SOLUTIONS.md#第一百四十章)
