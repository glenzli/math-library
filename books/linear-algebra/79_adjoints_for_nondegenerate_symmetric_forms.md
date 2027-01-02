# 第七十九章　非退化对称双线性型的伴随算子

设定义域和值域分别配备非退化对称双线性型。线性映射的伴随由这两个双线性型共同确定，在坐标下由相应型矩阵与转置矩阵表示。本章建立伴随的存在唯一性、代数运算及其与正交补的关系，并讨论自伴投影与非正定情形下自伴谱性质的限制。

## 79.1 伴随的定义与存在唯一性

固定有限维实向量空间 $V,W$，分别配有非退化对称双线性型 $b_V,b_W$。给定线性映射 $T:V\to W$，若线性映射 $T^*:W\to V$ 满足
$$
b_W(Tv,w)=b_V(v,T^*w)
\qquad(v\in V,\ w\in W),
\tag{79.1}
$$
则称其为 $T$ 相对于上述两个型的伴随。

**命题 79.1（伴随的存在唯一性）。** 每个 $T$ 有唯一伴随。

**证明。** 定义线性同构 $J_V:V\to V^*$ 为
$$
(J_Vv)(u)=b_V(u,v).
$$
其核为根空间，由非退化性知核为零；定义域和值域有限维且等维，故该映射为同构。类似地定义 $J_W$。由普通对偶映射 $T^\vee:W^*\to V^*$（$T^\vee\phi=\phi\circ T$），构造
$$
T^*=J_V^{-1}T^\vee J_W.
\tag{79.2}
$$
对任意 $v,w$，由该式可得 (79.1)。若另一线性映射亦满足此式，则其与 $T^*$ 之差作用于任意 $w$ 上所得向量与所有 $v$ 正交，由非退化性得差映射为零。$\square$

选定基后，设 $A,B$ 分别为 $b_V,b_W$ 的可逆对称矩阵，矩阵 $M$ 表示 $T$。设 $M_*$ 表示 $T^*$，则 (79.1) 等价于
$$
v^\top M^\top Bw=v^\top AM_*w
$$
对所有坐标向量 $v,w$ 成立，故
$$
M_*=A^{-1}M^\top B.
\tag{79.3}
$$
这里 $M$ 的尺寸为 $\dim W\times\dim V$，而 $M_*$ 的尺寸相反。若两个型都正定且两端使用正交归一基，则此式简化成普通转置。对给定的 $M$，伴随矩阵恰等于 $M^\top$ 的充要条件是 $M^\top B=AM^\top$，并不要求两个型正定。例如两端型矩阵均为负单位矩阵时，任意映射的伴随矩阵也是其转置。即使两端没有正定性，只要两个型非退化，式 (79.3) 仍成立。

## 79.2 伴随的代数运算、核与像

设线性映射 $S,T:V\to W$，以及 $U:W\to Z$，且设 $Z$ 同样有非退化对称型，则
$$
(S+T)^*=S^*+T^*,\quad (aT)^*=aT^*,\quad
(UT)^*=T^*U^*,\quad (T^*)^*=T.
\tag{79.4}
$$
其中 $a\in\mathbb R$。前两式由双线性与唯一性得到。复合的逆序公式由
$$
b_Z(UTv,z)=b_W(Tv,U^*z)=b_V(v,T^*U^*z)
$$
得到；双重伴随公式由对称性交换 (79.1) 两端的配对次序，再由伴随的唯一性得到。矩阵表达式表明伴随保持秩：左右乘可逆矩阵及转置均不改变秩。

对 $U_V\subseteq V$ 的正交补按 $b_V$ 定义，对 $U_W\subseteq W$ 的正交补按 $b_W$ 定义。由定义 (79.1)，对每个 $w\in W$，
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
分别利用双重伴随及非退化型的双重正交补公式 (77.2)，得到其余三条：
$$
\ker T=(\operatorname{im}T^*)^\perp,\quad
\operatorname{im}T^*=(\ker T)^\perp,\quad
\operatorname{im}T=(\ker T^*)^\perp.
\tag{79.6}
$$
最后两式的正交补分别在 $V,W$ 内取。这些关系式不要求两个型为正定。

## 79.3 自伴与正交投影

当 $V=W$ 且两端配备同一个型 $b$ 时，称 $T$ 为自伴算子，若满足 $T^*=T$。矩阵条件是 $M^\top A=AM$，而非一般地要求 $M^\top=M$。若 $P^2=P$ 是投影算子，则下列两条件等价：

- $P$ 自伴；
- $\ker P=(\operatorname{im}P)^\perp$。

由 (79.5)，自伴性蕴含上述核空间等式；反之，投影的幂等性给出 $V=\operatorname{im}P\oplus\ker P$，若直和的两项正交，则对任意 $x=u+v$、$y=u'+v'$（$u,u'$ 属于像，$v,v'$ 属于核），
$$
b(Px,y)=b(u,u')=b(x,Py).
$$
故 $P$ 自伴。如果这些条件成立，$\operatorname{im}P$ 的限制型必非退化，因为 $\operatorname{im}P\cap(\operatorname{im}P)^\perp=0$。第七十七章的正交直和投影公式 (77.5) 正是这种伴随意义下的自伴投影。

## 79.4 非正定型下的自伴谱性质

若 $T$ 自伴，$Tv=\lambda v,Tw=\mu w$，其中 $\lambda,\mu$ 为不同的实特征值，那么
$$
\lambda b(v,w)=b(Tv,w)=b(v,Tw)=\mu b(v,w),
$$
从而 $b(v,w)=0$。因此不同实特征值的特征空间彼此正交。

非正定型下，自伴性不足以保证存在实特征基。取 $A=\operatorname{diag}(1,-1)$，令
$$
M=\begin{pmatrix}1&1\\-1&-1\end{pmatrix}.
$$
$AM=\begin{pmatrix}1&1\\1&1\end{pmatrix}$ 对称，所以 $M$ 自伴；但 $M^2=0$ 且 $M\ne0$，故它的唯一特征值是零，不能对角化。其像等于核，是非零迷向直线。此外
$$
N=\begin{pmatrix}0&1\\-1&0\end{pmatrix}
$$
也满足 $AN$ 对称，但其特征多项式是 $t^2+1$，因而不存在实特征值。上述反例说明，正定内积谱定理的对角化及实谱结论不能仅由非退化型下的自伴性推出。

## 习题

<div data-mb-exercise="ch79-ex01">

**79.1** 令定义域型矩阵为 $A=\operatorname{diag}(1,-1)$，值域型矩阵为 $B=\operatorname{diag}(2,3)$，映射矩阵为 $M=\begin{pmatrix}1&2\\3&4\end{pmatrix}$。计算伴随矩阵并逐元素验证 $AM_*=M^\top B$。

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
