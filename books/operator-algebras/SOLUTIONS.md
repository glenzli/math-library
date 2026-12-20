# 习题解答

## 第一章

<div data-mb-solution="ch01-ex01-answer" data-mb-for="ch01-ex01">

**练习 1.1 解答。** 按定义 1.1 交换行列并取共轭，再相乘：
$$
A^*=\begin{pmatrix}1&1&0\\-i&0&1\end{pmatrix},\qquad
A^*A=\begin{pmatrix}2&i\\-i&2\end{pmatrix}.
$$
直接相乘可见，$(1,-i)^{\mathsf T}$ 和 $(1,i)^{\mathsf T}$ 分别是 $A^*A$ 对应于 $3$ 和 $1$ 的特征向量。两者线性无关，所以这就是全部特征值。由定理 1.9，$\|A\|=\sqrt3$。

取 $x=(1,-i)^{\mathsf T}/\sqrt2$。这是单位向量，而且 $A^*Ax=3x$。由命题 1.5，
$$
\|Ax\|_2^2=x^*A^*Ax=3x^*x=3.
$$
故这个 $x$ 取到了所求的最大值。

</div>

<div data-mb-solution="ch01-ex02-answer" data-mb-for="ch01-ex02">

**练习 1.2 解答。** $H$ 是厄米矩阵。由定义 1.3，若 $H\ge0$，分别把两个标准基向量代入二次型，就得到 $a,b\ge0$。对 $x=(u,v)^{\mathsf T}$，二次型为
$$
x^*Hx=a|u|^2+2\operatorname{Re}(\overline u zv)+b|v|^2.
$$

若 $a=0$ 而 $z\ne0$，取 $v=1$、$u=-tz$，其中 $t>0$。此时 $x^*Hx=b-2t|z|^2$，取足够大的 $t$ 就使它为负。因此在 $a=0$ 时，正性要求 $z=0$。反过来，若 $a=0$、$z=0$ 且 $b\ge0$，二次型就是 $b|v|^2$，所以 $H\ge0$。此时第一个标准基向量使二次型为零，故不正定。

若 $a>0$，配方得到
$$
x^*Hx=a\left|u+\frac za v\right|^2+
\left(b-\frac{|z|^2}{a}\right)|v|^2.
$$
若 $b-|z|^2/a\ge0$，这个式子总是非负；若该系数为负，取 $v=1$、$u=-z/a$，二次型就为负。因此在 $a>0$ 时，正性等价于 $ab\ge|z|^2$，这个条件也保证 $b\ge0$。两种情形合起来，得到所需的三个不等式。

在 $a>0$ 的情形下，若 $ab>|z|^2$，配方后的两项只能在 $u=v=0$ 时同时为零；若 $ab=|z|^2$，向量 $(-z/a,1)^{\mathsf T}$ 就是一个使二次型为零的非零向量。因此正定恰当 $a>0$ 且 $ab>|z|^2$。

</div>

<div data-mb-solution="ch01-ex03-answer" data-mb-for="ch01-ex03">

**练习 1.3 解答。** 取正交归一基
$$
u=\frac{(1,-1,0)^{\mathsf T}}{\sqrt2},\qquad
v=(0,0,1)^{\mathsf T},\qquad
w=\frac{(1,1,0)^{\mathsf T}}{\sqrt2}.
$$
直接相乘得到 $Pu=4u$、$Pv=4v$、$Pw=0$。由于 $P=P^*$，命题 1.5 给出 $P\ge0$。由定理 1.11，$P^{1/2}$ 在这三个方向上分别乘以 $2,2,0$，因此
$$
P^{1/2}=\frac P2=\begin{pmatrix}1&-1&0\\-1&1&0\\0&0&2\end{pmatrix}.
$$

把 $v$ 方向上的倍数改为 $-2$，其余两个方向不变，得到厄米矩阵
$$
Q=\begin{pmatrix}1&-1&0\\-1&1&0\\0&0&-2\end{pmatrix}.
$$
$Q^2$ 在 $u,v,w$ 上分别乘以 $4,4,0$，与 $P$ 在这组基上的作用相同，所以 $Q^2=P$。因为 $v^*Qv=-2$，所以 $Q$ 不正，也不同于 $P^{1/2}$。又因为 $Qu=2u$，而 $-P^{1/2}u=-2u$，所以 $Q$ 也不是 $-P^{1/2}$。

</div>

<div data-mb-solution="ch01-ex04-answer" data-mb-for="ch01-ex04">

**练习 1.4 解答。** 令
$$
U=\frac1{\sqrt2}\begin{pmatrix}I_k&I_k\\I_k&-I_k\end{pmatrix}.
$$
有 $U^*=U$，且分块相乘得 $U^2=I_{2k}$，所以 $U$ 是酉矩阵。再相乘可得
$$
X(A,B)U
=\frac1{\sqrt2}\begin{pmatrix}A+B&A-B\\A+B&-(A-B)\end{pmatrix}
=U\operatorname{diag}(A+B,A-B).
$$
故 $U^*X(A,B)U=\operatorname{diag}(A+B,A-B)$。任给 $C,D\in M_k(\mathbb C)$，取 $A=(C+D)/2$、$B=(C-D)/2$，就得到 $A+B=C$、$A-B=D$。因此这个变换把题中的矩阵族恰好送到命题 1.16 的两块块对角代数中。

映射 $T\mapsto U^*TU$ 复线性、可逆，且由 $UU^*=I_{2k}$ 可知它保乘法；由命题 1.2 可知它保伴随。它还把 $I_{2k}$ 送到自身。块对角代数对这些运算封闭，所以它的原像，也就是全体 $X(A,B)$，是含幺星子代数。

由于 $U$、$U^*$ 都保持向量长度，且 $y\mapsto Uy$ 是单位球面上的双射，定义 1.7 给出 $\|U^*X(A,B)U\|=\|X(A,B)\|$。另一方面，酉变换保留厄米性，而
$$
y^*U^*X(A,B)Uy=(Uy)^*X(A,B)(Uy).
$$
由于 $Uy$ 遍历整个空间，定义 1.3 给出变换前后的正性等价。最后应用命题 1.16，得到
$$
\|X(A,B)\|=\max\{\|A+B\|,\|A-B\|\},
$$
并且 $X(A,B)\ge0$ 当且仅当 $A+B\ge0$ 且 $A-B\ge0$。

</div>

<div data-mb-solution="ch01-ex05-answer" data-mb-for="ch01-ex05">

**练习 1.5 解答。** 由命题 1.5，$P$ 的特征值都非负。若没有正的特征值，则定理 1.4 给出 $P=0$，所以 $P^{1/2}=0\in\mathcal A$。

否则，设 $s_1,\ldots,s_\ell$ 是互不相同的正特征值，另设 $s_0=0$，无论零是不是 $P$ 的特征值。定义多项式
$$
p(t)=\sum_{j=1}^{\ell}\sqrt{s_j}
\prod_{\substack{0\le i\le\ell\\i\ne j}}
\frac{t-s_i}{s_j-s_i}.
$$
各插值点互不相同，所以分母非零。每个乘积都含有因子 $t-s_0=t$，故 $p(0)=0$。代入 $t=s_j$ 时，第 $j$ 项中的乘积为 $1$，其他项的乘积都为 $0$，故 $p(s_j)=\sqrt{s_j}$。于是对 $P$ 的每个特征值 $\lambda$，都有 $p(\lambda)=\sqrt{\lambda}$。

由于 $\mathcal A$ 对乘法封闭，$P,P^2,\ldots$ 都在 $\mathcal A$ 中。$p$ 没有常数项，所以 $p(P)$ 是这些正整数次幂的线性组合，不需要用到 $I_n\in\mathcal A$，从而 $p(P)\in\mathcal A$。用定理 1.4 写出 $P=U\operatorname{diag}(\lambda_1,\ldots,\lambda_n)U^*$。计算各次幂时，中间的 $U^*U$ 消去，因而
$$
p(P)=U\operatorname{diag}(p(\lambda_1),\ldots,p(\lambda_n))U^*
=U\operatorname{diag}(\sqrt{\lambda_1},\ldots,\sqrt{\lambda_n})U^*.
$$
由定理 1.11，右边正是 $P^{1/2}$，故 $P^{1/2}\in\mathcal A$。

</div>
