# 第七十九章　非退化对称型下的伴随算子

普通欧氏内积下，矩阵的转置给出伴随算子；若定义域和值域分别采用不同的非退化对称型，转置虽然依旧存在，却不能单独完成伴随关系。恰当的伴随必须同时记录两端空间的配对。这个区别既影响核、像、正交补之间的关系，也影响所谓自伴算子的谱性质：当配对允许负平方值时，正定谱定理的一些结论会完全失效，需要逐条重新核查其适用条件。

## 79.1 从配对定义伴随

固定实有限维向量空间 $V,W$，分别配有非退化对称双线性型 $b_V,b_W$。给定线性映射 $T:V\to W$，若线性映射 $T^*:W\to V$ 满足
$$
b_W(Tv,w)=b_V(v,T^*w)
\qquad(v\in V,\ w\in W),
\tag{79.1}
$$
就称它为 $T$ 相对于上述两个型的伴随。

**命题 79.1。** 每个 $T$ 有唯一伴随。

**证明。** 定义线性同构 $J_V:V\to V^*$ 为
$$
(J_Vv)(u)=b_V(u,v).
$$
其核是根空间，故为零；有限维且定义域和值域等维，所以确为同构。同样定义 $J_W$。由普通对偶映射 $T^\vee:W^*\to V^*$（$T^\vee\phi=\phi\circ T$），构造
$$
T^*=J_V^{-1}T^\vee J_W.
\tag{79.2}
$$
对每个 $v,w$，右边的定义给出 (79.1)。若另一个映射也满足此式，则其与 $T^*$ 的差作用在任意 $w$ 上所得向量与所有 $v$ 正交，由非退化性得差为零。$\square$

在固定基中，设 $A,B$ 分别为 $b_V,b_W$ 的可逆对称矩阵，矩阵 $M$ 表示 $T$。若 $M_*$ 表示 $T^*$，则 (79.1) 等价于
$$
v^\top M^\top Bw=v^\top AM_*w
$$
对所有坐标向量 $v,w$ 成立，故
$$
M_*=A^{-1}M^\top B.
\tag{79.3}
$$
这里 $M$ 的尺寸为 $\dim W\times\dim V$，而 $M_*$ 的尺寸相反。若两个型都正定且两端使用正交归一基，才简化成普通转置。即使两端没有正定性，只要两个型非退化，此式仍成立。

## 79.2 代数规则、核与像

设线性映射 $S,T:V\to W$，以及 $U:W\to Z$，并假定 $Z$ 同样有非退化对称型，则
$$
(S+T)^*=S^*+T^*,\quad (aT)^*=aT^*,\quad
(UT)^*=T^*U^*,\quad (T^*)^*=T.
\tag{79.4}
$$
其中 $a\in\mathbb R$。前两式来自双线性与唯一性。复合逆序公式由
$$
b_Z(UTv,z)=b_W(Tv,U^*z)=b_V(v,T^*U^*z)
$$
得到；双重伴随公式则由对称性把 (79.1) 的两端参数交换，再用唯一性得到。矩阵表达也清楚显示伴随保持秩：左右乘可逆矩阵不改秩，转置不改秩。

对 $U_V\subseteq V$ 的正交补理解为相对于 $b_V$，对 $U_W\subseteq W$ 的正交补理解为相对于 $b_W$。由定义 (79.1)，对每个 $w\in W$，
$$
\begin{aligned}
w\in(\operatorname{im}T)^\perp
&\Longleftrightarrow b_W(Tv,w)=0\quad(v\in V)\\
&\Longleftrightarrow b_V(v,T^*w)=0\quad(v\in V)\\
&\Longleftrightarrow T^*w=0.
\end{aligned}
$$
于是
$$
\ker T^*=(\operatorname{im}T)^\perp.
\tag{79.5}
$$
分别利用双重伴随及非退化型的双重正交补公式（上一章），得到其余三条：
$$
\ker T=(\operatorname{im}T^*)^\perp,\quad
\operatorname{im}T^*=(\ker T)^\perp,\quad
\operatorname{im}T=(\ker T^*)^\perp.
\tag{79.6}
$$
最后两式中正交补分别在 $V,W$ 内取。这些式子并不要求两个型为正定。

## 79.3 自伴与正交投影

当 $V=W$ 且两端配备同一个型 $b$ 时，称 $T$ 自伴，若 $T^*=T$。矩阵条件是 $M^\top A=AM$，而不是 $M^\top=M$。若 $P^2=P$ 是投影算子，则下面两个条件等价：

- $P$ 自伴；
- $\ker P=(\operatorname{im}P)^\perp$。

事实上由 (79.5)，若自伴则所述核等式成立；反之，投影给出 $V=\operatorname{im}P\oplus\ker P$，若两项正交，对于 $x=u+v$、$y=u'+v'$（$u,u'$ 属于像，$v,v'$ 属于核），
$$
b(Px,y)=b(u,u')=b(x,Py).
$$
故 $P$ 自伴。如果这些条件成立，$\operatorname{im}P$ 的限制型必非退化，因为 $\operatorname{im}P\cap(\operatorname{im}P)^\perp=0$。上一章给出的正交直和投影公式正是这种伴随意义下的自伴投影。

## 79.4 为什么非正定型没有通常的自伴谱定理

如果 $T$ 自伴，$Tv=\lambda v,Tw=\mu w$，其中 $\lambda,\mu$ 为不同的实特征值，那么
$$
\lambda b(v,w)=b(Tv,w)=b(v,Tw)=\mu b(v,w),
$$
从而 $b(v,w)=0$。因此不同实特征值的特征空间仍然正交。

然而，自伴并不保证能找到实特征基。取 $A=\operatorname{diag}(1,-1)$，令
$$
M=\begin{pmatrix}1&1\\-1&-1\end{pmatrix}.
$$
$AM=\begin{pmatrix}1&1\\1&1\end{pmatrix}$ 对称，所以 $M$ 自伴；但 $M^2=0$ 且 $M\ne0$，故它的唯一特征值是零，不能对角化。其非零像等于核，正是一条迷向线。此外
$$
N=\begin{pmatrix}0&1\\-1&0\end{pmatrix}
$$
也满足 $AN$ 对称，但其特征多项式是 $t^2+1$，连实特征值都没有。可见正定内积下用于谱定理的正性条件不是装饰，而是核心假设。

## 习题

<div data-mb-exercise="ch79-ex01">

**79.1** 令定义域型矩阵为 $A=\operatorname{diag}(1,-1)$，值域型矩阵为 $B=\operatorname{diag}(2,3)$，映射矩阵为 $M=\begin{pmatrix}1&2\\3&4\end{pmatrix}$。计算伴随并逐元素核对 $AM_*=M^\top B$。

</div>

<div data-mb-exercise="ch79-ex02">

**79.2** 在 $\mathbb R^2$ 的型矩阵 $A=\operatorname{diag}(1,-1)$ 下，取 $M=\begin{pmatrix}1&1\\0&0\end{pmatrix}$。求伴随、两个映射的核与像，并核对 (79.5) 和 (79.6)。

</div>

<div data-mb-exercise="ch79-ex03">

**79.3** 对 $A=\operatorname{diag}(1,-1)$ 和 $M=\begin{pmatrix}1&1\\-1&-1\end{pmatrix}$，验证自伴性，并计算实特征空间、矩阵平方与是否可以对角化。

</div>

<div data-mb-exercise="ch79-ex04">

**79.4** 仍取 $A=\operatorname{diag}(1,-1)$，考察 $N=\begin{pmatrix}0&1\\-1&0\end{pmatrix}$。验证自伴性、求特征多项式并判断是否有实特征值，说明这为何不与欧氏自伴谱定理矛盾。

</div>

<div data-mb-exercise="ch79-ex05">

**79.5** 在 $A=\operatorname{diag}(1,-1,1)$ 下，给出沿 $U^\perp$ 向 $U=\operatorname{span}(e_1+e_3)$ 的投影矩阵。验证幂等性、自伴性、像空间和核空间。

</div>
