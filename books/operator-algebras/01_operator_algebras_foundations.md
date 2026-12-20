# 第一章　矩阵星代数及其具体表示

在平面上，矩阵 $N=\begin{pmatrix}0&1\\0&0\end{pmatrix}$ 把向量 $(s,t)$ 送到 $(t,0)$。竖直单位向量变成水平单位向量，长度没有损失。可是再作用一次，无论从哪个向量出发，结果都是零。这就暴露出一个容易犯的错误：不能用 $N^2$ 衡量 $N$ 作用一次的伸缩。第一次作用把向量送到哪里，会影响第二次作用的结果；而我们原本只想知道第一次作用后，向量有多长。要把这两件事分开，可以从输出长度的平方入手。长度的平方是向量与自身的内积，于是问题变成：怎样把内积里两次出现的 $N$ 合并起来，又不把它误写成 $N^2$？

## 1.1 把矩阵移到内积的另一边

本章采用《量子理论的数学基础》第二章定义 2.1–2.2 的复内积与伴随约定，在此基础上讨论矩阵星子代数。本章的矩阵维数均为正整数。记 $M_{m,n}(\mathbb C)$ 为 $m$ 行 $n$ 列复矩阵的空间，简记 $M_n(\mathbb C)=M_{n,n}(\mathbb C)$。矩阵作用在列向量上。我们约定内积对第二个变量线性：
$$
\langle x,y\rangle=\sum_{j=1}^n\overline{x_j}y_j,\qquad
\|x\|_2=\sqrt{\langle x,x\rangle}
\quad(x,y\in\mathbb C^n).
$$

**定义 1.1（伴随）。** 对 $A=(a_{ij})\in M_{m,n}(\mathbb C)$，它的伴随是共轭转置矩阵 $A^*\in M_{n,m}(\mathbb C)$，即 $(A^*)_{ji}=\overline{a_{ij}}$。特别地，列向量 $x$ 的伴随 $x^*$ 是行向量，$\langle x,y\rangle=x^*y$。

**命题 1.2（伴随的特征与运算规则）。** 设 $A,D\in M_{m,n}(\mathbb C)$，$B\in M_{k,m}(\mathbb C)$，$\alpha,\beta\in\mathbb C$。矩阵 $A^*$ 是唯一满足下式的 $n$ 行 $m$ 列矩阵：对所有 $x\in\mathbb C^n$、$y\in\mathbb C^m$，
$$
\langle Ax,y\rangle=\langle x,A^*y\rangle.
$$
此外，
$$
(A^*)^*=A,\qquad
(\alpha A+\beta D)^*=\overline{\alpha}A^*+\overline{\beta}D^*,
\qquad (BA)^*=A^*B^*.
$$

**证明。** 展开左边得到
$$
\langle Ax,y\rangle
=\sum_{i=1}^m\sum_{j=1}^n\overline{x_j}\,\overline{a_{ij}}y_i
=\langle x,A^*y\rangle.
$$
若另一个矩阵 $T\in M_{n,m}(\mathbb C)$ 也满足这一内积等式，则对每个固定的 $y$，都有 $\langle x,(T-A^*)y\rangle=0$ 对所有 $x$ 成立。取 $x=(T-A^*)y$，可知 $(T-A^*)y=0$。因此 $T=A^*$。

转置和共轭各做两次都回到原值，共轭还会把系数 $\alpha,\beta$ 变成 $\overline\alpha,\overline\beta$，这给出前两条规则。对任意 $x\in\mathbb C^n$、$z\in\mathbb C^k$，连续移动两次矩阵可得
$$
\langle BAx,z\rangle=\langle Ax,B^*z\rangle
=\langle x,A^*B^*z\rangle.
$$
由刚证明的唯一性，$(BA)^*=A^*B^*$。

伴随不是把动作倒回去，因而不要求矩阵可逆。把内积等式中的 $y$ 取成 $Ax$，就得到 $\|Ax\|_2^2=x^*A^*Ax$。这才是导入中所要的合并方式：乘积是 $A^*A$，不是 $A^2$。

## 1.2 正性看的是二次型

**定义 1.3（厄米矩阵与正性）。** 设 $H\in M_n(\mathbb C)$。若 $H=H^*$，称 $H$ 为厄米矩阵（或自伴矩阵）。若 $H$ 是厄米矩阵，并且对每个 $x\in\mathbb C^n$ 都有 $x^*Hx\ge0$，称 $H$ 为正矩阵，记作 $H\ge0$。这里的“正”指半正定，允许二次型在非零向量上取零；若对每个非零 $x$ 都有 $x^*Hx>0$，则称 $H$ 正定。

当 $H$ 是厄米矩阵时，$\overline{\langle x,Hx\rangle}=\langle Hx,x\rangle=\langle x,Hx\rangle$，最后一步用了命题 1.2。因此定义中的大小比较是在实数中进行的。要检查所有方向上的二次型，可以先选一组适合 $H$ 的坐标。

**定理 1.4（有限维谱定理，外部输入）。** 若 $H\in M_n(\mathbb C)$ 且 $H=H^*$，则存在酉矩阵 $U\in M_n(\mathbb C)$ 和实数 $\lambda_1,\ldots,\lambda_n$，使得
$$
H=U\operatorname{diag}(\lambda_1,\ldots,\lambda_n)U^*.
$$
这里酉矩阵满足 $U^*U=UU^*=I_n$。$U$ 的列向量构成一组正交归一特征基，对应的特征值依次为 $\lambda_1,\ldots,\lambda_n$。这是《量子理论的数学基础》第二章定理 2.8 在标准 Hermite 内积下的矩阵形式，下文直接使用，不另证。

**命题 1.5（正性的谱判据）。** 厄米矩阵 $H\in M_n(\mathbb C)$ 为正，当且仅当它的每个特征值都非负。对任意 $A\in M_{m,n}(\mathbb C)$，都有 $A^*A\ge0$，且对每个 $x\in\mathbb C^n$ 都有 $x^*A^*Ax=\|Ax\|_2^2$。

**证明。** 对厄米矩阵 $H$，取定理 1.4 给出的分解。由于 $U$ 可逆，每个 $x$ 都可写成 $Uy$，并且
$$
x^*Hx=\sum_{j=1}^n\lambda_j|y_j|^2.
$$
若所有 $\lambda_j\ge0$，右边总是非负。反过来，若 $H\ge0$，令 $y$ 依次取各个标准基向量，就得到每个 $\lambda_j\ge0$。

对任意 $A\in M_{m,n}(\mathbb C)$，命题 1.2 给出 $(A^*A)^*=A^*A$，且 $\langle x,A^*Ax\rangle=\langle Ax,Ax\rangle$。右边非负，故 $A^*A\ge0$。

**反例 1.6（正性不是逐项非负）。** 矩阵 $F=\begin{pmatrix}0&1\\1&0\end{pmatrix}$ 的元素都非负，但取 $x=(1,-1)^{\mathsf T}$，有 $x^*Fx=-2$，所以 $F$ 不正。反过来，$G=\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$ 有负的元素，却是正矩阵：它是厄米矩阵，而且对 $x=(s,t)^{\mathsf T}$，有 $x^*Gx=|s-t|^2$。

## 1.3 最大伸缩与 $C^*$ 恒等式

沿不同方向输入单位向量，输出的长度可能不同。要给整个矩阵一个衡量伸缩的数，就取这些长度的上确界。

**定义 1.7（算子范数）。** 对 $A\in M_{m,n}(\mathbb C)$，定义
$$
\|A\|=\sup_{\substack{x\in\mathbb C^n\\\|x\|_2=1}}\|Ax\|_2.
$$
单位球面非空。逐行使用欧氏内积的柯西–施瓦茨不等式 $|\langle v,w\rangle|\le\|v\|_2\|w\|_2$，有
$$
\|Ax\|_2^2
=\sum_{i=1}^m\left|\sum_{j=1}^n a_{ij}x_j\right|^2
\le\left(\sum_{i=1}^m\sum_{j=1}^n|a_{ij}|^2\right)\|x\|_2^2.
$$
因此定义中的上确界有限。

**命题 1.8（范数与乘积估计）。** 定义 1.7 在每个 $M_{m,n}(\mathbb C)$ 上给出一个范数。对任意 $x\in\mathbb C^n$、$A\in M_{m,n}(\mathbb C)$ 和 $B\in M_{k,m}(\mathbb C)$，有
$$
\|Ax\|_2\le\|A\|\|x\|_2,\qquad \|BA\|\le\|B\|\|A\|.
$$

**证明。** 算子范数非负。若 $\|A\|=0$，则 $A$ 把每个标准基向量送到零，因此各列为零；零矩阵的范数也确实为零。对单位向量 $x$，有 $\|(\alpha A)x\|_2=|\alpha|\|Ax\|_2$，以及 $\|(A+D)x\|_2\le\|Ax\|_2+\|Dx\|_2$，其中 $D$ 与 $A$ 同形。取上确界便得到齐次性和三角不等式。

当 $x\ne0$ 时，把 $x/\|x\|_2$ 代入定义 1.7，得到第一条估计；当 $x=0$ 时两边都为零。接着对任意单位向量 $x$，先估计 $B(Ax)$，再估计 $Ax$，得到 $\|BAx\|_2\le\|B\|\|A\|$。取上确界即得第二条估计。

**定理 1.9（谱计算与 $C^*$ 恒等式）。** 若 $H\in M_n(\mathbb C)$ 是厄米矩阵，特征值为 $\lambda_1,\ldots,\lambda_n$，则 $\|H\|=\max_j|\lambda_j|$。对任意 $A\in M_{m,n}(\mathbb C)$，有
$$
\|A^*A\|=\lambda_{\max}(A^*A)=\|A\|^2,
$$
其中 $\lambda_{\max}$ 表示最大特征值。并且存在单位向量 $x\in\mathbb C^n$ 使 $\|Ax\|_2=\|A\|$，还有 $\|A^*\|=\|A\|$。当 $m=n$ 时，$\|A^*A\|=\|A\|^2$ 就是矩阵代数的 $C^*$ 恒等式。

**证明。** 对厄米矩阵 $H$，取定理 1.4 中的酉矩阵 $U$。由于 $\|Uy\|_2^2=y^*U^*Uy=\|y\|_2^2$，单位向量 $x$ 恰好可写成 $Uy$，其中 $y$ 也是单位向量。于是
$$
\|Hx\|_2^2=\sum_{j=1}^n|\lambda_j|^2|y_j|^2
\le \max_j|\lambda_j|^2.
$$
令 $y$ 为对应最大绝对值的标准基向量便取到等号，所以 $\|H\|=\max_j|\lambda_j|$。

现在取 $H=A^*A$。由命题 1.5，这个 $H$ 的特征值 $\lambda_j$ 全非负。仍用 $x=Uy$，对单位向量有
$$
\|Ax\|_2^2=x^*Hx=\sum_{j=1}^n\lambda_j|y_j|^2
\le\max_j\lambda_j.
$$
令 $y$ 为对应最大特征值的标准基向量，等号成立。于是 $\|A\|^2=\max_j\lambda_j=\|A^*A\|$。即使 $A=0$，这一取法也成立，此时每个单位向量都取到最大值。

最后，对 $A$ 和 $A^*$ 分别使用刚证明的等式，再用命题 1.8，有 $\|A\|^2\le\|A^*\|\|A\|$ 和 $\|A^*\|^2\le\|A\|\|A^*\|$。若 $A\ne0$，由 $(A^*)^*=A$ 可知 $A^*\ne0$，约去非零因子便得 $\|A^*\|=\|A\|$；若 $A=0$，等式也成立。

**例题 1.10（剪切的最大伸缩）。** 求 $S=\begin{pmatrix}1&2\\0&1\end{pmatrix}$ 的算子范数。

**解。** 先算 $S^*S$，而不是 $S$ 的特征值：
$$
S^*S=\begin{pmatrix}1&2\\2&5\end{pmatrix},\qquad
\det(\lambda I_2-S^*S)=\lambda^2-6\lambda+1.
$$
两个根为 $3+2\sqrt2$ 和 $3-2\sqrt2$。定理 1.9 给出 $\|S\|=\sqrt{3+2\sqrt2}=1+\sqrt2$。相比之下，$S$ 的两个特征值都是 $1$。所以定理中用特征值计算一般矩阵的范数时，不能把 $S^*S$ 换回 $S$。

## 1.4 正平方根不是逐项开方

$A^*A$ 记录的是输出长度的平方。能否在矩阵层面去掉这个平方？对正矩阵，谱定理给出了一种做法：开方的是各个特征方向上的数，不是矩阵元素。

**定理 1.11（正平方根）。** 对每个满足 $P\ge0$ 的 $P\in M_n(\mathbb C)$，恰有一个 $R\in M_n(\mathbb C)$ 满足 $R\ge0$ 且 $R^2=P$，记为 $P^{1/2}$。对 $P$ 的任一酉对角分解 $P=U\operatorname{diag}(\lambda_1,\ldots,\lambda_n)U^*$，有
$$
P^{1/2}=U\operatorname{diag}(\sqrt{\lambda_1},\ldots,\sqrt{\lambda_n})U^*.
$$

**证明。** 由定理 1.4 和命题 1.5，可以取这样的分解，且每个 $\lambda_j\ge0$。公式右边的矩阵 $R$ 是厄米矩阵，特征值为 $\sqrt{\lambda_j}$，由命题 1.5 可知 $R\ge0$。利用 $U^*U=I_n$ 相乘，得到 $R^2=P$。

为证唯一，设 $T\ge0$ 且 $T^2=P$。由定理 1.4 和命题 1.5，$T$ 有一组正交归一特征基 $v_j$，对应特征值 $\mu_j\ge0$。于是 $Pv_j=\mu_j^2v_j$。若 $Px=\lambda x$，将 $x$ 写成 $\sum_j c_jv_j$ 并比较坐标，得到 $(\mu_j^2-\lambda)c_j=0$。因此凡是贡献了非零分量的 $v_j$，其 $\mu_j$ 都等于 $\sqrt{\lambda}$，从而 $Tx=\sqrt{\lambda}\,x$。这说明 $T$ 在 $P$ 的每个特征空间上都只能按同一个确定的倍数作用。由定理 1.4，这些空间张成 $\mathbb C^n$，故 $T=R$。这个论证也涵盖重特征值和零特征值。

取 $R=(A^*A)^{1/2}$，由命题 1.5 和 $R^*R=R^2=A^*A$，对每个输入 $x$ 都有 $\|Rx\|_2^2=x^*A^*Ax=\|Ax\|_2^2$。$R$ 和 $A$ 不必给出同一个输出向量，但它们给出的输出长度相同。

**例题 1.12（在两个方向上分别开方）。** 求 $P_0=\begin{pmatrix}5&4\\4&5\end{pmatrix}$ 的正平方根。

**解。** 两个向量 $u_\pm=(1,\pm1)^{\mathsf T}/\sqrt2$ 构成正交归一基。直接相乘可得 $P_0u_+=9u_+$、$P_0u_-=u_-$。由于 $P_0$ 厄米且这两个特征值为正，命题 1.5 给出 $P_0\ge0$。由定理 1.11，正平方根在 $u_+$ 和 $u_-$ 方向上分别乘以 $3$ 和 $1$，因此
$$
P_0^{1/2}=3u_+u_+^*+u_-u_-^*
=\frac12\begin{pmatrix}4&2\\2&4\end{pmatrix}
=\begin{pmatrix}2&1\\1&2\end{pmatrix}.
$$

**反例 1.13（厄米平方根未必唯一）。** 反例 1.6 中的 $F$ 满足 $F^*=F$ 且 $F^2=I_2$，但 $F$ 不正。另一方面，$I_2$ 自己就是 $I_2$ 的正平方根。所以定理 1.11 中的“正”不能放宽为“厄米”。

## 1.5 对角与块对角的具体表示

在一整族矩阵里做计算时，要问的不只是两个矩阵能不能相乘，还要问乘积是否留在原来的族里。如果还要取伴随，就需要另一条封闭性。

**定义 1.14（星代数与具体表示）。** 带有共轭线性运算 $*$ 的复结合代数，若对任意元素 $X,Y$ 都有 $(X^*)^*=X$ 和 $(XY)^*=Y^*X^*$，就称为星代数。复线性子空间 $\mathcal A\subseteq M_n(\mathbb C)$ 若对乘法和矩阵伴随封闭，就称为矩阵星子代数；若还含有 $I_n$，则称它在 $M_n(\mathbb C)$ 中含幺。

从一个星代数到 $M_n(\mathbb C)$ 的复线性、保乘法、保星的映射，称为它在 $\mathbb C^n$ 上的具体星表示。表示若为单射，称为忠实；若把原代数的单位送到 $I_n$，称为含幺表示。

由命题 1.2，矩阵的伴随满足定义中的星运算规则。矩阵星子代数沿用原矩阵的算子范数，因而也继承定理 1.9 的 $C^*$ 恒等式。

**例题 1.15（对角表示）。** 设 $r\ge1$，在 $\mathbb C^r$ 中逐坐标相乘，取星为逐坐标共轭。验证 $D(z)=\operatorname{diag}(z_1,\ldots,z_r)$ 是忠实的含幺星表示，并求其范数与正性判据。

**解。** $D$ 复线性。对角矩阵相乘时，各个对角元分别相乘，所以 $D(zw)=D(z)D(w)$；取伴随后，各个对角元分别共轭，所以 $D(z^*)=D(z)^*$。读回对角元就得到 $z$，而 $D(1,\ldots,1)=I_r$，故表示忠实且含幺。由于 $D(z)^*D(z)=\operatorname{diag}(|z_1|^2,\ldots,|z_r|^2)$，定理 1.9 给出 $\|D(z)\|=\max_j|z_j|$。$D(z)$ 为厄米矩阵恰当每个 $z_j$ 都是实数；再用命题 1.5，得到 $D(z)\ge0$ 恰当每个 $z_j$ 都是非负实数。

对角表示让每个坐标只作用在一个方向上。若把每个方向换成一组坐标，就可以让一个完整的矩阵块在这组坐标内作用。

**命题 1.16（块对角表示）。** 设 $r\ge1$、$n_1,\ldots,n_r\ge1$，$d=\sum_j n_j$。在 $\prod_{j=1}^r M_{n_j}(\mathbb C)$ 上逐分量做线性运算、乘法和取星。则
$$
\Phi(A_1,\ldots,A_r)=\operatorname{diag}(A_1,\ldots,A_r)\in M_d(\mathbb C)
$$
是忠实的含幺星表示，且
$$
\|\Phi(A_1,\ldots,A_r)\|=\max_{1\le j\le r}\|A_j\|.
$$
块对角矩阵 $\Phi(A_1,\ldots,A_r)$ 为正，当且仅当每个 $A_j$ 都为正。此时它的正平方根是 $\Phi(A_1^{1/2},\ldots,A_r^{1/2})$。

**证明。** 把列向量 $x\in\mathbb C^d$ 分成 $r$ 段 $x_j\in\mathbb C^{n_j}$。块对角矩阵把各段分别送到 $A_jx_j$，所以相加、数乘和先后作用都逐块进行。取共轭转置则把各对角块换成 $A_j^*$，其余块仍为零。这验证了 $\Phi$ 复线性、保乘法和保星。读回每个对角块可知 $\Phi$ 是单射；各块都是单位矩阵时，像是 $I_d$。

记 $L=\max_j\|A_j\|$。由命题 1.8，
$$
\|\Phi(A_1,\ldots,A_r)x\|_2^2
=\sum_j\|A_jx_j\|_2^2
\le L^2\sum_j\|x_j\|_2^2=L^2\|x\|_2^2.
$$
选一个满足 $\|A_j\|=L$ 的块，在该块放入定理 1.9 给出的取到最大伸缩的单位向量，其余各段置零，就取到了这个上界。

块对角矩阵是厄米矩阵恰当各块都是厄米矩阵。它的二次型是 $\sum_j x_j^*A_jx_j$。若各块都正，则和非负；反过来，只让其中一段变化、其余段置零，就能检验该块的正性。若各块都正，把各块的正平方根放回原位，所得矩阵仍为正，且平方是原矩阵。由定理 1.11 的唯一性，这就是所求的正平方根。

**例 1.17（块内的乘法可以不交换）。** 在命题 1.16 中取块大小为 $2,1$。用导入中的 $N$ 构造 $X=\operatorname{diag}(N,0)$、$Y=\operatorname{diag}(N^*,0)$，其中末块是 $1\times1$ 零矩阵。$XY$ 的首块是 $NN^*=\operatorname{diag}(1,0)$，而 $YX$ 的首块是 $N^*N=\operatorname{diag}(0,1)$。所以 $XY\ne YX$，这与普通对角代数不同。

**反例 1.18（乘法封闭不等于取星封闭）。** 全体 $2\times2$ 上三角矩阵含 $I_2$，对线性运算封闭。若 $X,Y$ 都是上三角矩阵，则 $(XY)_{21}=X_{21}Y_{11}+X_{22}Y_{21}=0$，故它们也对乘法封闭。但是 $N$ 属于这一族，$N^*=\begin{pmatrix}0&0\\1&0\end{pmatrix}$ 却不属于。所以上三角矩阵构成矩阵子代数，但不是星子代数。

## 习题

[查看本章题解](SOLUTIONS.md#第一章)

<div data-mb-exercise="ch01-ex01">

**练习 1.1。** 设 $A=\begin{pmatrix}1&i\\1&0\\0&1\end{pmatrix}$。求 $A^*$、$A^*A$ 和 $\|A\|$，再给出一个满足 $\|Ax\|_2=\|A\|$ 的单位向量 $x\in\mathbb C^2$。

</div>

<div data-mb-exercise="ch01-ex02">

**练习 1.2。** 设 $a,b\in\mathbb R$、$z\in\mathbb C$，令 $H=\begin{pmatrix}a&z\\\overline z&b\end{pmatrix}$。证明 $H\ge0$ 当且仅当 $a\ge0$、$b\ge0$ 且 $|z|^2\le ab$。再判定 $H$ 何时正定。注意单独处理 $a=0$。

</div>

<div data-mb-exercise="ch01-ex03">

**练习 1.3。** 设
$$
P=\begin{pmatrix}2&-2&0\\-2&2&0\\0&0&4\end{pmatrix}.
$$
证明 $P\ge0$ 并求 $P^{1/2}$。再给出一个既不是 $P^{1/2}$ 也不是 $-P^{1/2}$ 的厄米平方根，并说明它为什么不正。

</div>

<div data-mb-exercise="ch01-ex04">

**练习 1.4。** 设 $k\ge1$。对 $A,B\in M_k(\mathbb C)$，令 $X(A,B)=\begin{pmatrix}A&B\\B&A\end{pmatrix}$。证明全体 $X(A,B)$ 构成 $M_{2k}(\mathbb C)$ 的含幺星子代数。用 $A+B$ 和 $A-B$ 表示 $\|X(A,B)\|$，并给出 $X(A,B)\ge0$ 的充要条件。

</div>

<div data-mb-exercise="ch01-ex05">

**练习 1.5。** 设 $\mathcal A\subseteq M_n(\mathbb C)$ 是矩阵星子代数，不要求含有 $I_n$。证明若 $P\in\mathcal A$ 且 $P\ge0$，则 $P^{1/2}\in\mathcal A$。提示：构造一个常数项为零的多项式，使它在 $P$ 的每个特征值 $\lambda$ 上取值为 $\sqrt{\lambda}$。

</div>
