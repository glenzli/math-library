# 第二十八章　对称矩阵的单重特征值沿参数移动时，怎样直接读出速度与曲率

此前各章已经利用谱轮廓、残差与 Riesz 投影保持一个谱簇的身份。本章研究较基础的实对称矩阵族：一个孤立单重特征值如何随实参数变化，特征向量的变化什么时候会变得敏感。通过归一化特征方程和正交补上的逆，可以精确计算一阶速度与二阶曲率。它还解释了线性矩阵族的极大特征值为何在局部具有非负曲率，以及接近重根时哪些公式必须停止使用。

## 28.1　归一化特征方程与简单特征值的延拓

设 $A(t)\in\mathbb R^{n\times n}$ 在某个实开区间内为 $C^2$ 的实对称矩阵族，$n\ge2$。设在 $t=t_0$ 有单重特征值 $\lambda_0$ 及对应单位向量 $u_0$。定义方程
$$
 \mathcal F(t,u,\lambda)=
 \begin{pmatrix}(A(t)-\lambda I)u\\(u^\mathsf T u-1)/2\end{pmatrix}=0.
 \tag{28.1}
$$
归一化约束使特征向量的任意尺度自由消失，但仍有正负号的离散选择。局部取 $u^\mathsf T u_0>0$，固定这个符号。

**定理 28.1（简单归一特征对的正则延拓）。** 在 $t_0$ 的充分小邻域内，存在唯一的近 $(u_0,\lambda_0)$ 的 $C^2$ 特征对 $(u(t),\lambda(t))$，满足 (28.1)。

**证明。** 方程对 $(u,\lambda)$ 的线性化在初始点为
$$
 (\delta u,\delta\lambda)\longmapsto
 \begin{pmatrix}(A(t_0)-\lambda_0 I)\delta u-u_0\delta\lambda\\
                u_0^\mathsf T\delta u\end{pmatrix}.
$$
若线性化结果为零，用 $u_0^\mathsf T$ 左乘第一块，由对称性和特征方程，得 $-\delta\lambda=0$；然后 $(A(t_0)-\lambda_0 I)\delta u=0$。因 $\lambda_0$ 单重，其核为 $\operatorname{span}(u_0)$，第二块又要求正交于 $u_0$，所以 $\delta u=0$。这是等维线性映射，核零故可逆。由有限维隐函数定理，存在唯一局部 $C^2$ 解。通过缩小邻域，符号条件自动保持。证毕。

在此邻域内也可保持 $\lambda(t)$ 单重。理由是实对称矩阵的排序特征值连续，第28.5节将给出直接的范数连续界；初始正谱隙不会在充分小的变化下立刻消失。

## 28.2　一阶特征值灵敏度

**定理 28.2（特征值导数）。** 对上述单位特征向量支，有
$$
 \lambda'(t)=u(t)^\mathsf T A'(t)u(t).
 \tag{28.2}
$$

**证明。** 对 $A(t)u(t)=\lambda(t)u(t)$ 求导，
$$
 A'u+Au'=\lambda'u+\lambda u'.
$$
左乘 $u^\mathsf T$，利用 $u^\mathsf T A=\lambda u^\mathsf T$，消去含 $u'$ 的两项，同时 $u^\mathsf T u=1$，得到 (28.2)。证毕。

如果 $A(t)=A_0+tB$，则 $\lambda'(t)=u(t)^\mathsf T B u(t)$。仅凭 $B$ 的 Rayleigh 商上下界即有
$$
 \lambda_{\min}(B)\le\lambda'(t)\le\lambda_{\max}(B),
$$
但特征值速度仍可能随参数变化，因为方向 $u(t)$ 自身在旋转。

## 28.3　正交补逆给出特征向量导数

记 $P=uu^\mathsf T$、$P_\perp=I-P$。在单重特征值处，定义谱隙
$$
 g(t)=\min_{\mu\in\sigma(A(t)),\ \mu\ne\lambda(t)}
                           |\mu-\lambda(t)|>0.
$$
对称性保证 $u^\perp$ 在 $A$ 下不变，且在此空间上 $A-\lambda I$ 可逆。

**定理 28.3（方向导数与谱隙界）。** 归一化向量支满足
$$
 u'= -\bigl((A-\lambda I)|_{u^\perp}\bigr)^{-1}P_\perp A'u,
 \qquad
 \|u'\|_2\le\frac{\|P_\perp A'u\|_2}{g}\le\frac{\|A'\|_2}{g}.
 \tag{28.3}
$$
特征空间的正交投影导数满足 $\|P'\|_2=\|u'\|_2$。

**证明。** 由 $u^\mathsf T u=1$，得到 $u^\mathsf T u'=0$，所以 $u'\in u^\perp$。将特征方程导数整理为 $(A-\lambda I)u'=\lambda'u-A'u=-P_\perp A'u$，在正交补上取逆便得首式。该受限对称算子的特征值是其他谱值与 $\lambda$ 的差，故逆范数为 $1/g$，给出两个界。

再由 $P'=u'u^\mathsf T+u(u')^\mathsf T$。若 $u'=0$ 则结论显然；若不为零，取正交组 $u,u'/\|u'\|$，此算子在其张成的二维空间上为 $\begin{pmatrix}0&\|u'\|\\\|u'\|&0\end{pmatrix}$，在正交补上为零。因此算子范数恰为 $\|u'\|$。证毕。

这表明谱隙趋小会使一般方向变得敏感，但若 $P_\perp A'u$ 本身很小或为零，特征向量仍可能缓慢变化。仅知道小谱隙不意味着每一个特征分支的导数都必然很大。

## 28.4　二阶特征值曲率

在某个固定参数处，取实对称矩阵的正交特征基 $\{u,u_2,\ldots,u_n\}$，对应特征值 $\lambda,\lambda_2,\ldots,\lambda_n$。其他特征值可以相互重复，只要求当前的 $\lambda$ 单重。

**定理 28.4（简单特征值的二阶公式）。** 在上述条件下，
$$
 \lambda''=u^\mathsf T A''u
       +2\sum_{j=2}^n\frac{|u_j^\mathsf T A'u|^2}{\lambda-\lambda_j}.
 \tag{28.4}
$$
因而
$$
 |\lambda''-u^\mathsf T A''u|
      \le\frac{2\|P_\perp A'u\|_2^2}{g}.
 \tag{28.5}
$$

**证明。** 对 (28.2) 求导，使用 $A'$ 对称，
$\lambda''=u^\mathsf T A''u+2(u')^\mathsf T A'u$。
由 (28.3) 展开于其余特征基，得到
$$
 u'=\sum_{j=2}^n
     \frac{u_j^\mathsf T A'u}{\lambda-\lambda_j}u_j .
$$
代入即得 (28.4)。每个分母的绝对值至少为 $g$，分子的和为 $\|P_\perp A'u\|_2^2$（Parseval 恒等式），用三角不等式得 (28.5)。证毕。

在线性矩阵族 $A_0+tB$ 中，$A''=0$。若当前 $\lambda$ 是最大特征值且单重，所有分母为正，故 $\lambda''\ge0$；若为最小特征值且单重，则 $\lambda''\le0$。中间特征值的分母可能有正有负，所以曲率没有统一符号。极大、极小特征值的全局凸凹性还可直接由变分公式得到：
$$
 \lambda_{\max}(A_0+tB)=\max_{\|u\|=1}(u^\mathsf T A_0 u+t u^\mathsf TBu)
$$
是仿射函数族的逐点上确界，因而凸；相应最小值作为下确界为凹。这一全局论证不要求处处单重。

一个可检验例子是
$$
 A(t)=\begin{pmatrix}t&\delta\\\delta&-t\end{pmatrix},
 \qquad \delta>0.
$$
其特征值为 $\lambda_\pm(t)=\pm\sqrt{t^2+\delta^2}$，间隙为 $2\sqrt{t^2+\delta^2}$。在 $t=0$，最大特征值 $\delta$ 的单位向量为 $(1,1)^\mathsf T/\sqrt2$，另一个特征向量为 $(1,-1)^\mathsf T/\sqrt2$，$A'=\operatorname{diag}(1,-1)$ 将前者送到后者。公式 (28.4) 给 $\lambda_+''(0)=2/(2\delta)=1/\delta$，与直接微分一致。当 $\delta$ 变小，曲率及方向导数可增大；若直接取 $\delta=0$，两排序特征值变为 $\pm |t|$，在原点不再可微。此时简单特征值假设已经失效。

## 28.5　附：有限扰动下如何保住单重特征值

**引理 28.5（Weyl 特征值扰动界）。** 对两实对称矩阵 $A,\widetilde A$，将其特征值分别降序记为 $\lambda_1\ge\cdots\ge\lambda_n$ 与 $\widetilde\lambda_1\ge\cdots\ge\widetilde\lambda_n$。则
$$
 |\lambda_j-\widetilde\lambda_j|
             \le\|A-\widetilde A\|_2\quad (1\le j\le n).
 \tag{28.6}
$$

**证明。** 令 $\epsilon=\|A-\widetilde A\|_2$。每个单位向量的 Rayleigh 商差绝对值不超过 $\epsilon$，而降序 $j$ 号特征值的极大极小公式为
$$
 \lambda_j(A)=\max_{\dim L=j}\ \min_{\substack{u\in L\\\|u\|=1}}u^\mathsf T Au.
$$
在每个候选子空间的最小值上先应用 Rayleigh 商差界，再取最大，得到两个方向的不等式，合并即得 (28.6)。证毕。

若初始单重特征值与其他谱值至少相距 $g_0>0$，而 $\|A(t)-A(t_0)\|_2\le\epsilon<g_0/2$，则该排序位置仍与其他位置至少相距 $g_0-2\epsilon>0$。因此在这样的参数区间内，可用一阶和二阶公式，并以 $g_0-2\epsilon$ 作分母的统一下界。若条件不成立，仅说明此证书无法保证继续单重，不表示一定发生重根；遇到无法验证的场合，应把接近的谱值作为一个谱簇研究。下一章正是这一情形。

## 习题

<div data-mb-exercise="ch28-ex01">

**28.1　对角族。** 取 $A(t)=\operatorname{diag}(2+t,1-t)$。在 $t=0$ 附近求最大特征值的 $\lambda'$、$\lambda''$、$u'$，并核对 (28.3) 与 (28.4)。

</div>

<div data-mb-exercise="ch28-ex02">

**28.2　旋转的特征方向。** 在第28.4节的二维例子中取 $\delta=2$、$t=0$，求 $\lambda_+'(0)$、$\lambda_+''(0)$ 和可取的 $u_+'(0)$。

</div>

<div data-mb-exercise="ch28-ex03">

**28.3　中间特征值的正负曲率。** 取 $A_0=\operatorname{diag}(2,0,-1)$，线性扰动 $B$ 只有两个对称条目 $B_{12}=B_{21}=1$ 非零，求中间特征值在零点的二阶导数。若改为只有 $B_{23}=B_{32}=1$ 非零，结果如何？

</div>

<div data-mb-exercise="ch28-ex04">

**28.4　向量变化的上界。** 假设某处 $g=0.4$ 且 $\|P_\perp A'u\|_2=0.1$，求 $\|u'\|_2$、$\|P'\|_2$ 及 $|\lambda''-u^\mathsf T A''u|$ 的可验证上界。

</div>

<div data-mb-exercise="ch28-ex05">

**28.5　单重延拓的有限扰动证书。** 某初始特征值与其他谱的距离至少为三。若矩阵沿区间与初始矩阵的算子范数差不超过一，求区间内最小谱隙的保证值。若扰动上界改为二，是否由 (28.6) 足以证明仍单重？

</div>

[查看本章题解](SOLUTIONS.md#第二十八章)
