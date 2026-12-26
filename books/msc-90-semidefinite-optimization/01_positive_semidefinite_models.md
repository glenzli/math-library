# 第一章　一道二次约束怎样变成矩阵可行性

在标定一个二维装置时，设读数 $x_1+2x_2$ 必须等于 $1$。两个调节量的平方和要尽量小。可以引入一个上限 $t$，改为最小化 $t$，但还得保留 $t\ge x_1^2+x_2^2$。把三个未知量放进一个对称矩阵，就能用该矩阵的非负性表达这条约束。之后即使再加入其他线性等式和矩阵约束，目标仍可只用线性函数表示。

## 1.1 用所有方向测试一张矩阵

固定 $n\ge1$。记 $\mathbb S^n$ 为实对称 $n$ 阶矩阵组成的向量空间。对 $X\in\mathbb S^n$，称 $X$ **半正定**，记作 $X\succeq0$，若每个 $v\in\mathbb R^n$ 都满足 $v^{\mathsf T}Xv\ge0$。若对每个非零 $v$ 都是严格不等式，称 $X$ **正定**，写作 $X\succ0$。把半正定矩阵组成的集合记为 $\mathbb S^n_+$。实对称矩阵的谱分解表明，半正定等价于全部特征值非负，正定等价于全部特征值为正。

半正定矩阵可以相加，也可乘以非负实数。对每个 $v$，条件 $v^{\mathsf T}Xv\ge0$ 给出矩阵空间中的闭半空间，取交集可见 $\mathbb S^n_+$ 是闭凸锥。测试 $v=e_i$ 给出 $X_{ii}\ge0$，但非负对角线本身不够。例如 $\begin{pmatrix}1&2\\2&1\end{pmatrix}$ 在方向 $(1,-1)$ 上给出 $-2$。同样，行列式为正也不足以分辨半正定性，$\operatorname{diag}(-1,-1,1)$ 就有两个负特征值。

对 $X,Z\in\mathbb S^n$，定义**迹内积**

$$
\langle Z,X\rangle=\operatorname{tr}(ZX)=\sum_{i,j} Z_{ij}X_{ij}.
$$

非对角元在坐标展开时出现两次。取 $X=vv^{\mathsf T}$ 则 $\langle Z,X\rangle=v^{\mathsf T}Zv$，把方向测试放回这个内积里。

**命题 1.1（半正定锥的对偶）。** 对 $Z\in\mathbb S^n$，有 $Z\succeq0$ 当且仅当对所有 $X\succeq0$ 都有 $\langle Z,X\rangle\ge0$。

**证明。** 若二者半正定，将 $X$ 写成 $\sum_i\lambda_i q_i q_i^{\mathsf T}$，其中 $\lambda_i\ge0$、$q_i$ 为单位特征向量。于是

$$
\langle Z,X\rangle=\sum_i\lambda_i q_i^{\mathsf T}Zq_i\ge0.
$$

反过来，可以测试任意 $X=vv^{\mathsf T}$，恰得 $v^{\mathsf T}Zv\ge0$。因此用迹内积定义的对偶锥仍是 $\mathbb S_+^n$。$\square$

## 1.2 从分块二次式消去一组变量

给定 $A\in\mathbb S^m$、$D\in\mathbb S^k$、$B\in\mathbb R^{m\times k}$，其中 $m,k\ge1$。写

$$
M=\begin{pmatrix} A&B\\ B^{\mathsf T}&D\end{pmatrix}.
$$

**命题 1.2（正定块的 Schur 补）。** 若 $D\succ0$，则 $M\succeq0$ 当且仅当 $A-BD^{-1}B^{\mathsf T}\succeq0$。在同一假设下，$M\succ0$ 当且仅当 $A-BD^{-1}B^{\mathsf T}\succ0$。

**证明。** 对任意 $(u,v)\in\mathbb R^m\times\mathbb R^k$，配方得

$$
\begin{pmatrix}u\\v\end{pmatrix}^{\mathsf T}M\begin{pmatrix}u\\v\end{pmatrix}
=u^{\mathsf T}(A-BD^{-1}B^{\mathsf T})u
 +(v+D^{-1}B^{\mathsf T}u)^{\mathsf T}D(v+D^{-1}B^{\mathsf T}u).
$$

取 $v=-D^{-1}B^{\mathsf T}u$ 得到必要性。若 Schur 补半正定，两项都非负。若 Schur 补正定，在非零对 $(u,v)$ 中，$u\ne0$ 时第一项为正，$u=0$ 时 $v\ne0$ 则第二项为正。$\square$

若 $D$ 奇异，用它求逆的公式已无定义。例如当 $D=(0)$、$A=(t)$、$B=(1)$ 时，对 $u=1$ 的二次式为 $t+2v$，能取负值。更一般地，若整个块矩阵半正定，则必须有 $Bv=0$ 对每个 $v\in\ker D$ 成立。固定 $u$，让第二分量取 $sv$，相应二次式为 $u^{\mathsf T}Au+2s u^{\mathsf T}Bv$。对所有 $s\in\mathbb R$ 非负迫使 $u^{\mathsf T}Bv=0$，再用 $u$ 的任意性得出结论。

## 1.3 读出矩阵中的上限

仿射矩阵约束形如 $F_0+\sum_{i=1}^p x_iF_i\succeq0$，其中 $p\ge1$，各 $F_i$ 是同阶固定实对称矩阵，$x\in\mathbb R^p$。这种约束称为**线性矩阵不等式**。带这类约束和线性等式的线性目标优化是半定规划。也可直接以 $X\in\mathbb S^n_+$ 为变量，对 $X$ 施加线性等式并最小化迹内积。下一章采用后一种形状，这便于逐项写出对偶。

在开头的问题中，$x=(x_1,x_2)^{\mathsf T}$，取 $D=I_2$ 后命题 1.2 给出恰好的上限约束

$$
\begin{pmatrix}t&x^{\mathsf T}\\ x&I_2\end{pmatrix}\succeq0
\quad\Longleftrightarrow\quad t\ge \|x\|_2^2.
$$

这个矩阵由 $t,x_1,x_2$ 仿射组成。另加 $x_1+2x_2=1$ 后，Cauchy–Schwarz 不等式给出 $1\le5\|x\|_2^2$，故 $t\ge1/5$。取 $x=(1/5,2/5)^{\mathsf T}$ 和 $t=1/5$ 就达到下界。此时 Schur 补为零，整个矩阵在边界上。保持同一个 $x$ 而增大 $t$ 则得到正定的可行矩阵。给定的线性等式可以与严格的矩阵可行性同时成立，而最优矩阵仍是奇异的。

## 练习

<div data-mb-exercise="sdp-01-ex01">

**习题 1.1。** 取 $M=\begin{pmatrix}2&-1\\-1&2\end{pmatrix}$、$v=(1,2)^{\mathsf T}$。判断 $M$ 是否正定，并分别用迹内积和二次式计算 $\langle M,vv^{\mathsf T}\rangle$。

</div>

<div data-mb-exercise="sdp-01-ex02">

**习题 1.2。** 确定 $\begin{pmatrix}4&z\\z&1\end{pmatrix}$ 半正定及正定的全部 $z\in\mathbb R$，并找出半正定但非正定时的一条核向量。

</div>

<div data-mb-exercise="sdp-01-ex03">

**习题 1.3。** 令 $A=\begin{pmatrix}1&1\\1&1\end{pmatrix}$、$B(t)=\begin{pmatrix}1&t\\t&1\end{pmatrix}$。确定 $B(t)\succeq0$ 的范围。在哪个 $t$ 下，两个非零半正定矩阵的迹内积为零？算出这时的 $AB(t)$。

</div>

<div data-mb-exercise="sdp-01-ex04">

**习题 1.4。** 判断 $\begin{pmatrix}t&1&s\\1&1&0\\s&0&0\end{pmatrix}\succeq0$ 对实数 $s,t$ 的准确条件。右下块奇异，直接从二次式出发。

</div>

<div data-mb-exercise="sdp-01-ex05">

**习题 1.5。** 用一个三阶线性矩阵不等式写出 $\min\{x_1^2+x_2^2:2x_1-x_2=3\}$ 的上限模型，求其最优点及值，并找一个正定可行矩阵。

</div>
