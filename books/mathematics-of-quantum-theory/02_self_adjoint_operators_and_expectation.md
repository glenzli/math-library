# 第二章　自伴矩阵与测量均值

一台仪器只有两种读数：$1$ 和 $-1$。如果十次测量中有九次读到 $1$，一次读到 $-1$，这十次的平均数就是 $4/5$。仪器并没有因此多出第三种读数。如果每次都重新制备同一个状态，而两种读数的概率分别是 $9/10$ 和 $1/10$，那么按概率算出的均值也是 $4/5$。这个数由状态和测量决定，不必等到真的测了十次才有定义。

前章给出了标准正交基下的结果概率：每个基标签的概率是相应坐标的模平方。这里给一些标签配上相同的实数读数，再把同读数的概率相加。现在反过来问：能不能只给一个矩阵，就从中找出读数和对应的子空间？如果只关心均值，又能不能不先把这些子空间一一找出来？

## 2.1 复空间里，转置还不够

让矩阵记录读数的一种办法，是要求它在每个测量子空间上只做数乘：如果这个子空间的读数是 $\lambda$，就让其中的每个向量 $u$ 满足 $Au=\lambda u$。反过来，从一个给定矩阵寻找这样的方向时，$\lambda$ 未必是实数，不同读数的方向也未必正交。要排除这两种情形，先要弄清一个矩阵怎样从内积的一边移到另一边。

**定义 2.1（Hermite 内积）。** 设 $V$ 是有限维复向量空间。Hermite 内积是映射 $\langle\cdot,\cdot\rangle:V\times V\to\mathbb C$，满足：对任意 $x,y,z\in V$ 和 $\alpha,\beta\in\mathbb C$，
$$
\langle x,\alpha y+\beta z\rangle
=\alpha\langle x,y\rangle+\beta\langle x,z\rangle,
\qquad
\langle x,y\rangle=\overline{\langle y,x\rangle}.
$$
此外，$\langle x,x\rangle$ 是非负实数，且等于零当且仅当 $x=0$。记 $\|x\|=\sqrt{\langle x,x\rangle}$；若 $\langle x,y\rangle=0$，就说 $x$ 与 $y$ 正交。

这里固定采用第二个位置线性的约定。若系数在第一个位置，先用共轭对称性交换两个向量，再把系数提出并取共轭，得到 $\langle\alpha x,y\rangle=\overline{\alpha}\langle x,y\rangle$。后面证明特征值为实数，靠的正是这两个位置对系数的不同处理。

**定义 2.2（自伴）。** 设 $V$ 是带 Hermite 内积的有限维复向量空间。若线性映射 $A:V\to V$ 对任意 $x,y\in V$ 都满足
$$
\langle Ax,y\rangle=\langle x,Ay\rangle,
$$
则称 $A$ 为自伴的。

在 $\mathbb C^n$ 的标准内积 $\langle x,y\rangle=x^*y$ 中，星号表示共轭转置。若也用 $A$ 表示映射在标准基下的矩阵，那么 $\langle Ax,y\rangle=x^*A^*y$，而 $\langle x,Ay\rangle=x^*Ay$。两式对所有 $x,y$ 相等，当且仅当 $A^*=A$：必要性可以让 $x,y$ 分别取各标准基向量，逐项比较矩阵条目。在一般内积下，应回到定义 2.2，不能脱离内积只看矩阵条目。

**例 2.3（复对称不等于自伴）。** 在带标准内积的 $\mathbb C^2$ 中，
$$
B=\begin{pmatrix}0&i\\ i&0\end{pmatrix}
$$
满足 $B^{\mathsf T}=B$，却有 $B^*=-B\ne B$。取 $u=(1,1)^{\mathsf T}/\sqrt 2$，则 $Bu=(i,i)^{\mathsf T}/\sqrt 2=iu$。如果把实矩阵的对称条件原样搬过来，就会把 $i$ 也纳入候选读数。

## 2.2 实数读数与正交方向

**定义 2.4（特征值与特征空间）。** 设 $V$ 是有限维复向量空间，$A:V\to V$ 是线性映射。若 $\lambda\in\mathbb C$ 满足：存在 $u\in V$，$u\ne0$，使 $Au=\lambda u$，则称 $\lambda$ 为 $A$ 的特征值，称这样的 $u$ 为对应的特征向量。对每个特征值 $\lambda$，相应的特征空间为
$$
E_\lambda=\ker(A-\lambda I)=\{x\in V:Ax=\lambda x\},
$$
其中 $I$ 是 $V$ 上的恒等映射。特征空间包含零向量，但特征向量不能取零；否则任意 $\lambda$ 都会满足特征值的检验式。

**命题 2.5（实特征值与正交性）。** 设 $V$ 是带 Hermite 内积的有限维复向量空间，$A:V\to V$ 是自伴线性映射。则 $A$ 的每个特征值都是实数。如果 $u,v$ 分别是对应不同特征值 $\lambda,\mu$ 的特征向量，那么 $\langle u,v\rangle=0$。

**证明。** 设 $Au=\lambda u$，其中 $u\ne0$。由定义 2.1 的内积约定和定义 2.2 的自伴等式，
$$
\overline{\lambda}\|u\|^2
=\langle Au,u\rangle
=\langle u,Au\rangle
=\lambda\|u\|^2.
$$
正定性给出 $\|u\|^2>0$，所以 $\overline{\lambda}=\lambda$，即 $\lambda$ 为实数。

若还有 $Av=\mu v$，则用同一个自伴等式得到
$$
\overline{\lambda}\langle u,v\rangle
=\langle Au,v\rangle
=\langle u,Av\rangle
=\mu\langle u,v\rangle.
$$
由于 $\overline{\lambda}=\lambda$，当 $\lambda\ne\mu$ 时，只能有 $\langle u,v\rangle=0$。

**例 2.6（不能去掉“不同”）。** 在带标准内积的 $\mathbb C^2$ 中，$A=I$ 是自伴的。向量 $u=(1,0)^{\mathsf T}$ 和 $v=(1,1)^{\mathsf T}$ 都是对应特征值 $1$ 的特征向量，但 $\langle u,v\rangle=1$。事实上，这里每个非零向量都对应读数 $1$。因此，寻找正交方向的任务不是证明任取两个特征向量都正交，而是从中选出一组足以张成整个空间的向量。

## 2.3 沿正交补找下一条方向

命题 2.5 回答了已经找到的特征方向有什么性质，却没有保证能找到第一条方向。这一步借用代数基本定理（《复分析》定理 4.10）：每个次数至少为一的复系数多项式，在 $\mathbb C$ 中至少有一个零点。

**引理 2.7（复特征值存在）。** 设 $V$ 是正维有限维复向量空间，$A:V\to V$ 是任意线性映射。则 $A$ 至少有一个复特征值。

**证明。** 取 $V$ 的一组基，记 $A$ 的矩阵为 $M$，维数为 $n\ge1$。多项式 $p(t)=\det(tI-M)$ 的最高次项是 $t^n$：在行列式展开中，只有从每一个对角位置都取出 $t$ 才能得到这一项。由代数基本定理，存在 $\lambda\in\mathbb C$ 使 $p(\lambda)=0$。于是 $\lambda I-M$ 的列线性相关，存在非零坐标列 $c$ 满足 $(\lambda I-M)c=0$。取 $u$ 为 $c$ 在所选基下代表的向量，就有 $u\ne0$ 且 $Au=\lambda u$。

找到一条特征方向后，可以试着把它从空间里分出去。但不能随便选一个补空间：矩阵可能把补空间里的向量送到外面。下面选正交补，并用自伴等式检查它是否真的能单独处理。

**定理 2.8（有限维谱定理）。** 设 $V$ 是带 Hermite 内积的有限维复向量空间，$A:V\to V$ 是自伴线性映射。则 $V$ 有一组由 $A$ 的特征向量构成的正交归一基，且对应的特征值均为实数。若 $V=\{0\}$，取空基。

**证明。** 对 $n=\dim V$ 作归纳。$n=0$ 时空基满足结论。设 $n\ge1$，且结论对维数 $n-1$ 成立。由引理 2.7，$A$ 有一个非零特征向量。把它除以范数，得到单位向量 $e$，满足 $Ae=\lambda e$；由命题 2.5，$\lambda$ 为实数。

令 $W=(\mathbb Ce)^\perp=\{x\in V:\langle e,x\rangle=0\}$。这是线性泛函 $\langle e,\cdot\rangle$ 的核。任取 $x\in V$，写成
$$
x=e\langle e,x\rangle+\bigl(x-e\langle e,x\rangle\bigr).
$$
因 $\langle e,e\rangle=1$ 且内积对第二个位置线性，括号内的向量属于 $W$。若 $\alpha e$ 也属于 $W$，则 $\alpha=\langle e,\alpha e\rangle=0$。因此 $V=\mathbb Ce\oplus W$，两项正交，且 $\dim W=n-1$。

现在取 $w\in W$。由定义 2.2，
$$
\langle e,Aw\rangle=\langle Ae,w\rangle
=\overline{\lambda}\langle e,w\rangle=0.
$$
所以 $Aw\in W$。限制映射 $A|_W:W\to W$ 仍是自伴的：在 $W$ 上沿用原来的内积，定义 2.2 的等式对任意两个 $W$ 中的向量仍成立。由归纳假设，$W$ 有一组由 $A|_W$ 的特征向量构成的正交归一基。这些向量也是 $A$ 的特征向量。把 $e$ 加入这组基，所得向量仍正交归一，并由上述直和分解张成 $V$。

在这样的基下，$A$ 的矩阵是实对角矩阵：第 $j$ 列是 $Ae_j=\lambda_j e_j$ 的坐标。对角线上可能多次出现同一个数；按测量读数来组织这些方向时，应该把相同的数归到一组。

**命题 2.9（谱分解）。** 设 $V$ 是带 Hermite 内积的有限维复向量空间，$A:V\to V$ 是自伴线性映射。记 $\Lambda$ 为 $A$ 的特征值集合，则 $\Lambda$ 是有限实数集，$V$ 是各特征空间 $E_\lambda$ 的正交直和。对每个 $\lambda\in\Lambda$，到 $E_\lambda$ 的正交投影 $P_\lambda:V\to V$ 称为相应的谱投影。有
$$
\sum_{\lambda\in\Lambda}P_\lambda=I,
\qquad
A=\sum_{\lambda\in\Lambda}\lambda P_\lambda.
$$
若 $V=\{0\}$，则 $\Lambda$ 为空，两式中的空和为零算子，此时 $I$ 也是零算子。

**证明。** 取定理 2.8 给出的正交归一特征向量基 $e_1,\ldots,e_n$，写 $Ae_j=\lambda_j e_j$。对 $x=\sum_j c_j e_j$，比较系数可知，$Ax=\lambda x$ 当且仅当每个满足 $\lambda_j\ne\lambda$ 的下标 $j$ 都有 $c_j=0$。因此，只有基中出现过的 $\lambda_j$ 才是特征值，而 $E_\lambda$ 正好由对应 $\lambda$ 的那组基向量张成。各组彼此正交，合起来张成 $V$。

对任意 $x=\sum_j c_j e_j$，有
$$
P_\lambda x=\sum_{j:\,\lambda_j=\lambda} c_j e_j.
$$
右边属于 $E_\lambda$，余下的分量与 $E_\lambda$ 正交，因此它是所求的投影。满足这两个条件的向量唯一，因为任意两个这样的向量之差既在 $E_\lambda$ 中，又与 $E_\lambda$ 正交，只能是零。把各组分量相加得到 $x$；先分别乘以该组的 $\lambda$ 再相加，则得到 $\sum_j c_j\lambda_j e_j=Ax$。这就证明了两个算子等式。

## 2.4 从谱投影求测量均值

在每个 $E_\lambda$ 中选一组正交归一基，合起来得到 $V$ 的一组正交归一基。把它用作测量基，即先在这组基的坐标中应用第一章定义 1.8 的概率规则，再把所有读数同为 $\lambda$ 的标签合并。若 $e_j$ 枚举 $E_\lambda$ 的所选基，概率之和是 $\sum_j|\langle e_j,\psi\rangle|^2=\|P_\lambda\psi\|^2$，所以不依赖特征空间内的选基。第一章定义 1.4 把相差单位复相位的向量视为同一状态；若 $|\zeta|=1$，则 $P_\lambda(\zeta\psi)=\zeta P_\lambda\psi$，上述概率也不依赖单位代表。本节只由此说明读数概率，不讨论测后状态。

**定义 2.10（谱测量与期望）。** 设 $V\ne\{0\}$ 是带 Hermite 内积的有限维复向量空间，$A:V\to V$ 是自伴线性映射，且 $\psi\in V$ 满足 $\|\psi\|=1$。测量 $A$ 时，对每个 $\lambda\in\Lambda$，读到 $\lambda$ 的概率是 $p_\psi(\lambda)=\|P_\lambda\psi\|^2$。测量期望定义为
$$
\mathbb E_\psi[A]=\sum_{\lambda\in\Lambda}\lambda\,p_\psi(\lambda).
$$

这些概率非负。由命题 2.9，$\psi=\sum_\lambda P_\lambda\psi$，且各分量彼此正交；展开 $\langle\psi,\psi\rangle$ 时，交叉项都为零，所以 $\sum_\lambda p_\psi(\lambda)=1$。即使一个特征空间有多个正交方向，它也只对应一个读数。计算概率时，要取在整个特征空间上的投影。

**命题 2.11（期望的内积公式）。** 设 $V\ne\{0\}$ 是带 Hermite 内积的有限维复向量空间，$A:V\to V$ 是自伴线性映射，$\psi\in V$ 是单位向量。则定义 2.10 中的期望满足
$$
\mathbb E_\psi[A]=\langle\psi,A\psi\rangle,
\qquad
\min\Lambda\le \mathbb E_\psi[A]\le\max\Lambda.
$$

**证明。** 对每个 $\lambda\in\Lambda$，投影的性质给出 $\psi-P_\lambda\psi\perp E_\lambda$，故
$$
\langle\psi,P_\lambda\psi\rangle
=\langle P_\lambda\psi,P_\lambda\psi\rangle
=\|P_\lambda\psi\|^2.
$$
利用命题 2.9 的谱分解，再用定义 2.1 中第二个位置的线性，得到
$$
\langle\psi,A\psi\rangle
=\sum_{\lambda\in\Lambda}\lambda\langle\psi,P_\lambda\psi\rangle
=\sum_{\lambda\in\Lambda}\lambda\,p_\psi(\lambda)
=\mathbb E_\psi[A].
$$
最后，每个 $\lambda$ 都介于 $\min\Lambda$ 和 $\max\Lambda$ 之间。把这些不等式分别乘以非负的 $p_\psi(\lambda)$ 再求和，由概率之和为 $1$ 即得上下界。

公式中 $A\psi$ 放在内积的第二个位置。对自伴 $A$，定义 2.2 也保证 $\langle A\psi,\psi\rangle=\langle\psi,A\psi\rangle$；这不是任意矩阵都有的性质。若只求均值，内积公式让我们省去求谱投影的步骤；但两种算法算的是同一个数。

**例题 2.12（一个二维测量）。** 在 $\mathbb C^2$ 的标准内积下，给定
$$
A=\begin{pmatrix}0&i\\-i&0\end{pmatrix},
\qquad
\psi=\frac1{\sqrt5}\begin{pmatrix}2\\-i\end{pmatrix}.
$$
求谱投影、各读数的概率与均值，再用内积公式核对均值。

**解。** 共轭转置给出 $A^*=A$，且 $\|\psi\|^2=(4+1)/5=1$。由 $\det(tI-A)=t^2-1$，读数为 $1$ 和 $-1$。对 $\lambda=\pm1$，特征方程的第一行给出 $x_2=-i\lambda x_1$，代回第二行也成立。归一化后得到
$$
u_+=\frac1{\sqrt2}\begin{pmatrix}1\\-i\end{pmatrix},
\qquad
u_-=\frac1{\sqrt2}\begin{pmatrix}1\\i\end{pmatrix}.
$$
由命题 2.9，相应的谱投影满足 $P_++P_-=I$ 和 $P_+-P_-=A$，所以 $P_\pm=(I\pm A)/2$。也可以沿各单位特征向量计算投影长度：
$$
\langle u_+,\psi\rangle=\frac{3}{\sqrt{10}},
\qquad
\langle u_-,\psi\rangle=\frac{1}{\sqrt{10}}.
$$
因此 $p_\psi(1)=9/10$，$p_\psi(-1)=1/10$，均值为 $9/10-1/10=4/5$。直接相乘则有
$$
A\psi=\frac1{\sqrt5}\begin{pmatrix}1\\-2i\end{pmatrix},
\qquad
\langle\psi,A\psi\rangle=\frac{2\cdot1+i(-2i)}{5}=\frac45.
$$
这就是开头的那组概率。均值 $4/5$ 介于两个读数之间，却不是任何一次测量会给出的读数。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1** 在 $\mathbb C^2$ 上取内积 $\langle x,y\rangle_G=\overline{x_1}y_1+4\overline{x_2}y_2$。令
$$
M=\begin{pmatrix}0&4\\1&0\end{pmatrix}.
$$
分别判断 $M$ 对标准内积和对 $\langle\cdot,\cdot\rangle_G$ 是否自伴，并求一组相对于 $\langle\cdot,\cdot\rangle_G$ 正交归一的特征向量基。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2** 在带标准内积的 $\mathbb C^2$ 中，令 $B=\begin{pmatrix}1&1\\0&2\end{pmatrix}$。求出两个特征空间，说明 $B$ 虽然有两个实特征值，却没有由特征向量组成的正交归一基。特征值 $1$ 的特征空间的正交补是否被 $B$ 映回自身？

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3** 在带标准内积的 $\mathbb C^3$ 中，令
$$
A=\begin{pmatrix}2&1&0\\1&2&0\\0&0&1\end{pmatrix},
\qquad
\psi=\frac1{\sqrt2}\begin{pmatrix}1\\0\\i\end{pmatrix}.
$$
求各读数对应的投影向量 $P_\lambda\psi$、读数的概率及均值。解释为什么在二维特征空间内改选一组正交归一基，不会改变相应读数的概率。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4** 设 $A$ 是非零有限维复 Hermite 内积空间上的自伴算子，最小和最大特征值分别为 $a,b$。证明：单位状态的测量期望等于 $a$ 当且仅当状态属于 $E_a$；等于 $b$ 当且仅当状态属于 $E_b$。再对任意 $m\in[a,b]$ 构造一个期望等于 $m$ 的单位状态，注意 $a=b$ 的情形。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5** 设 $n\ge1$，$C$ 是 $\mathbb C^n$ 上的矩阵，内积取标准内积。若对每个单位向量 $\psi$，$\langle\psi,C\psi\rangle$ 都是实数，证明 $C=C^*$。若只检验坐标全为实数的单位向量，这一结论对任意 $n$ 还成立吗？

</div>
