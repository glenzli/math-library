# 第二章　矩阵代数上的态与密度矩阵

给定一个二阶矩阵 $A=(a_{ij})$，怎样把它读成一个数？最直接的办法之一是取两个对角元的平均。另一个办法是取单位向量 $u=\frac{1}{\sqrt 2}(1,1)^T$，计算 $u^*Au$。这两种规则对每个对角矩阵都给出相同的数。可是，如果 $A$ 的对角元全为零，两个非对角元都为一，第一种规则给出零，第二种却给出一：这个矩阵交换两个坐标，恰好把 $u$ 保持不动。

因此，就算知道一条规则在所有对角矩阵上的读数，也还不知道它怎样读整个矩阵。我们要找一种记录完整规则的方法。读数应当与加法和复数数乘相容，应当把单位矩阵读成一，还应当对形如 $B^*B$ 的输入给出非负实数。这些要求能否用一个矩阵来表达？要回答这个问题，先看怎样从最简单的输入逐项取回信息。

## 2.1 从矩阵单位读出泛函

沿用前章矩阵星代数的具体表示：对正整数 $n$，$M_n(\mathbb C)$ 中的矩阵作用在列向量空间 $\mathbb C^n$ 上，乘法是通常的矩阵乘法，星运算 $A\mapsto A^*$ 是共轭转置。记 $I_n$ 为单位矩阵，$e_1,\ldots,e_n$ 为标准基，内积写作 $x^*y$。矩阵单位 $E_{ij}=e_i e_j^*$ 只有第 $i$ 行第 $j$ 列的条目是一，其余全为零。每个 $A=(a_{ij})$ 都可以写成 $\sum_{i,j=1}^n a_{ij}E_{ij}$。

先把正性和归一化放在一边。一个复线性泛函在这 $n^2$ 个矩阵单位上的取值，已经决定它在所有矩阵上的取值。若用乘积的迹来储存这些数，取出其中一项时，两个下标的次序会倒过来。这里的迹 $\operatorname{Tr}A=\sum_{k=1}^n a_{kk}$ 不除以维数。

**命题 2.1（迹表示）。** 设 $n\ge 1$，$\varphi:M_n(\mathbb C)\to\mathbb C$ 是复线性泛函。存在唯一的 $R\in M_n(\mathbb C)$，使得对每个 $A\in M_n(\mathbb C)$，
$$
\varphi(A)=\operatorname{Tr}(RA).
$$
这个矩阵由 $R_{ji}=\varphi(E_{ij})$ 给出，其中 $1\le i,j\le n$。

**证明。** 对任意 $R$，乘积 $RE_{ij}$ 只有第 $j$ 列可能非零，而且这一列就是 $R$ 的第 $i$ 列。因此 $\operatorname{Tr}(RE_{ij})=R_{ji}$。若所求的表示成立，把 $A$ 取成 $E_{ij}$ 就确定了 $R$ 的每个条目，所以至多有一个这样的矩阵。

反过来，按 $R_{ji}=\varphi(E_{ij})$ 填好矩阵。对任意 $A=\sum_{i,j}a_{ij}E_{ij}$，由迹和 $\varphi$ 的复线性，
$$
\operatorname{Tr}(RA)
=\sum_{i,j}a_{ij}\operatorname{Tr}(RE_{ij})
=\sum_{i,j}a_{ij}\varphi(E_{ij})
=\varphi(A).
$$

这里没有对 $\varphi(E_{ij})$ 取复共轭，只是交换了它在记录矩阵中的行列位置。若 $R$ 是对角矩阵，迹表示就退回到对角元的加权和；若 $R$ 有非零的非对角条目，则用相应的矩阵单位作输入，就能读出这些条目。

## 2.2 正性与迹一条件

记录矩阵已经找到了，但它的条目还可以任意取。要把读数的非负要求翻译成矩阵条件，关键是用 $B^*B$ 去检验不同的向量方向，而不是只看标准基的方向。

**定义 2.2（态与密度矩阵）。** 设 $n\ge 1$。复线性泛函 $\varphi:M_n(\mathbb C)\to\mathbb C$ 称为**态**，若它满足两条条件：对每个 $B\in M_n(\mathbb C)$，$\varphi(B^*B)$ 是非负实数；并且 $\varphi(I_n)=1$。前一条称为正性，后一条称为归一化。

矩阵 $R\in M_n(\mathbb C)$ 称为**半正定**，记作 $R\ge 0$，若 $R=R^*$，且对每个 $x\in\mathbb C^n$，$x^*Rx\ge 0$。半正定且迹为一的矩阵称为**密度矩阵**。半正定允许非零向量上的二次型取零。

接下来反复用到一个直接的迹计算。对任意 $A\in M_n(\mathbb C)$ 和 $x\in\mathbb C^n$，
$$
\operatorname{Tr}(Axx^*)
=\sum_{k=1}^n (Ax)_k\overline{x_k}
=x^*Ax
=\sum_{k=1}^n x_k(x^*A)_k
=\operatorname{Tr}(xx^*A).
\tag{2.1}
$$
若 $u$ 是单位向量，记 $P_u=uu^*$。因为 $P_u x=u(u^*x)$，而 $x-P_u x$ 垂直于 $u$，所以 $P_u$ 是到直线 $\mathbb C u$ 的正交投影。

**命题 2.3（态的矩阵判据）。** 设 $n\ge 1$，$\varphi:M_n(\mathbb C)\to\mathbb C$ 是复线性泛函，$R$ 是命题 2.1 中满足 $\varphi(A)=\operatorname{Tr}(RA)$ 的矩阵。则 $\varphi$ 有正性当且仅当 $R\ge 0$，而 $\varphi(I_n)=1$ 当且仅当 $\operatorname{Tr}R=1$。因此，每个态有唯一的密度矩阵，每个密度矩阵也通过迹表示给出一个态。

**证明。** 假设 $\varphi$ 有正性。对任意 $x\in\mathbb C^n$，取 $B=e_1x^*$，则 $B^*B=xx^*$。由式 (2.1)，
$$
x^*Rx=\operatorname{Tr}(Rxx^*)=\varphi(B^*B)\ge 0.
$$
这里还不能预先假定 $R$ 自伴。取 $x=e_i$，可知每个 $R_{ii}$ 都是实数。对 $i<j$，再分别取 $x=e_i+e_j$ 和 $x=e_i+\mathrm{i}e_j$，从所得的实数中减去 $R_{ii}+R_{jj}$，就知道
$$
R_{ij}+R_{ji}\in\mathbb R,\qquad
\mathrm{i}(R_{ij}-R_{ji})\in\mathbb R.
$$
第一式说明两项的虚部相反，第二式说明两项的实部相等，故 $R_{ji}=\overline{R_{ij}}$。这就证明了 $R=R^*$，从而 $R\ge 0$。

反过来，设 $R\ge 0$。给定任意 $B\in M_n(\mathbb C)$，令 $x_k=B^*e_k$。由于 $\sum_k e_ke_k^*=I_n$，有 $B^*B=\sum_k x_kx_k^*$。再用式 (2.1)，
$$
\varphi(B^*B)=\sum_{k=1}^n x_k^*R x_k\ge 0.
$$
最后，代入 $A=I_n$ 就得到 $\varphi(I_n)=\operatorname{Tr}R$。迹表示本身对 $A$ 是复线性的，唯一性由命题 2.1 保证。

以下将 $A\mapsto\operatorname{Tr}(RA)$ 简记为 $\varphi_R$。

**例 2.4（带虚数项的读数）。** 在 $M_2(\mathbb C)$ 上考虑复线性泛函
$$
\varphi(A)=\frac{a_{11}+a_{22}}2+\frac{\mathrm{i}}2(a_{12}-a_{21}).
$$
求它的迹表示矩阵，并判断它是不是态。

两个对角矩阵单位的读数都是 $1/2$。另外，$\varphi(E_{12})=\mathrm{i}/2$，$\varphi(E_{21})=-\mathrm{i}/2$。按命题 2.1，$\varphi(E_{12})$ 应放在矩阵的第 $2$ 行第 $1$ 列，所以
$$
R=\frac12
\begin{pmatrix}1&-\mathrm{i}\\ \mathrm{i}&1\end{pmatrix}
=P_u,\qquad u=\frac1{\sqrt 2}\begin{pmatrix}1\\ \mathrm{i}\end{pmatrix}.
$$
$R$ 自伴，且 $x^*Rx=|u^*x|^2\ge 0$，迹为一。由命题 2.3，$\varphi$ 是态。式 (2.1) 还给出 $\varphi(A)=u^*Au$。取 $x=\frac1{\sqrt 2}(1,-\mathrm{i})^T$，就有 $u^*x=0$；这个密度矩阵并不要求每个非零方向的二次型都严格为正。

**例 2.5（对角读数看不到的边界）。** 对实数 $s\ge 0$，令
$$
R_s=\frac12\begin{pmatrix}1&s\\s&1\end{pmatrix}.
$$
每个 $R_s$ 都自伴且迹为一，$\varphi_{R_s}(E_{11})$ 与 $\varphi_{R_s}(E_{22})$ 始终都是 $1/2$。然而，对 $x=(a,b)^T$，
$$
x^*R_sx=\frac{1+s}{4}|a+b|^2+\frac{1-s}{4}|a-b|^2.
$$
当 $0\le s\le 1$ 时，两项都非负，所以由命题 2.3，$\varphi_{R_s}$ 是态。取 $v=\frac1{\sqrt 2}(1,-1)^T$，则由式 (2.1)，$\varphi_{R_s}(P_v)=(1-s)/2$。在 $s=1$ 时，这个方向的读数恰好为零；只要 $s>1$，读数就变成负数。由于 $P_v^*P_v=P_v$，这是真正违反正性的输入。越过边界时，两个对角读数没有任何变化。

## 2.3 哪些态不能再拆开

若 $R_1,R_2$ 是密度矩阵，$t$ 是满足 $0\le t\le 1$ 的实数，那么 $tR_1+(1-t)R_2$ 仍自伴，二次型是两个非负数的加权和，迹也仍为一。由命题 2.3 和迹的线性，
$$
t\varphi_{R_1}+(1-t)\varphi_{R_2}
=\varphi_{tR_1+(1-t)R_2}.
$$
因此，混合两条读数规则，只需混合它们的密度矩阵。反过来问：哪些态根本不能由两个不同的态这样配出？

**定义 2.6（纯态）。** 设 $n\ge 1$，$\varphi$ 是 $M_n(\mathbb C)$ 上的态。若对任意两个态 $\varphi_1,\varphi_2$ 和任意实数 $0<t<1$，等式 $\varphi=t\varphi_1+(1-t)\varphi_2$ 都蕴含 $\varphi_1=\varphi_2=\varphi$，则称 $\varphi$ 为**纯态**。不是纯态的态称为**混合态**。这里不取 $t=0$ 或 $t=1$，因为那样总有一项完全不参与读数。

这里引用线性代数中已知的有限维谱定理：若 $H=H^*\in M_n(\mathbb C)$，则 $\mathbb C^n$ 有一组由 $H$ 的特征向量组成的标准正交基 $u_1,\ldots,u_n$，对应特征值 $\lambda_k$ 为实数。于是 $H=\sum_k\lambda_k P_{u_k}$，因为等式两边在每个基向量上的作用相同。

**命题 2.7（谱分解与纯态判据）。** 设 $n\ge 1$，$\varphi$ 是 $M_n(\mathbb C)$ 上的态，$R$ 是它的密度矩阵。取 $R$ 的任一组标准正交特征基 $u_1,\ldots,u_n$，对应特征值为 $\lambda_1,\ldots,\lambda_n$。则 $\lambda_k\ge 0$，$\sum_k\lambda_k=1$，且对每个 $A\in M_n(\mathbb C)$，
$$
\varphi(A)=\sum_{k=1}^n\lambda_k u_k^*Au_k.
$$
此外，$\varphi$ 是纯态，当且仅当 $R$ 的秩为一，也当且仅当 $R=P_u$ 对某个单位向量 $u$ 成立。

**证明。** 由命题 2.3，$R$ 半正定，所以 $\lambda_k=u_k^*Ru_k\ge 0$。对谱分解 $R=\sum_k\lambda_k P_{u_k}$ 取迹，由式 (2.1) 知 $\operatorname{Tr}P_{u_k}=1$，故 $\sum_k\lambda_k=1$。再对 $\operatorname{Tr}(RA)$ 用式 (2.1)，就得到所述的读数公式。对单位向量 $u$，$P_u$ 的二次型为 $|u^*x|^2$，迹为一，因此它确实给出一个态。谱分解还表明，$R$ 秩为一恰好意味着只有一个非零特征值，而这个特征值必为一，即 $R=P_u$。

若 $R$ 的秩至少为二，重排特征值，使 $0<\lambda_1<1$。写成
$$
R=\lambda_1P_{u_1}+(1-\lambda_1)S,\qquad
S=\frac{1}{1-\lambda_1}\sum_{k=2}^n\lambda_k P_{u_k}.
$$
$S$ 是半正定矩阵，迹为一。又因为 $Su_1=0$ 而 $P_{u_1}u_1=u_1$，这两个密度矩阵不同。由命题 2.1，它们给出的态不同，故 $\varphi$ 不是纯态。

现在设 $R=P_u$。若 $\varphi$ 是两个态以权重 $t,1-t$ 混合而成，其中 $0<t<1$，记两态的密度矩阵为 $R_1,R_2$。由命题 2.1 的唯一性，$P_u=tR_1+(1-t)R_2$。对每个 $v\perp u$，左侧的二次型为零，所以右侧两个非负项都必须为零。

对半正定矩阵 $S$，用谱定理写 $S=\sum_k\mu_kP_{w_k}$，其中 $\mu_k\ge 0$。若 $v^*Sv=\sum_k\mu_k|w_k^*v|^2=0$，那么凡是 $\mu_k>0$ 的项都有 $w_k^*v=0$，故 $Sv=\sum_k\mu_k w_k(w_k^*v)=0$。反向蕴含直接由 $Sv=0$ 得到。因此
$$
v^*Sv=0\quad\Longleftrightarrow\quad Sv=0
\qquad(S\ge 0).
\tag{2.2}
$$
将式 (2.2) 用于 $R_1,R_2$，可知它们都在 $u^\perp$ 上为零。又因为 $R_j$ 自伴，对 $v\perp u$ 有 $v^*R_j u=(R_j v)^*u=0$，所以 $R_j u$ 是 $u$ 的倍数。把任意向量拆成沿 $u$ 和垂直于 $u$ 的两部分，便知 $R_j$ 是 $P_u$ 的标量倍数。由 $\operatorname{Tr}R_j=1$，这个倍数只能是一。于是 $R_1=R_2=P_u$，这正是定义 2.6 要求的纯性。

秩判据也涵盖一阶情形：唯一的密度矩阵是 $(1)$，它的秩为一，所以唯一的态是纯态。对任意阶数，命题 2.7 中的读数公式还说明，虽然态的值域是 $\mathbb C$，它在自伴矩阵 $A$ 上的读数是实数，因为每个 $u_k^*Au_k$ 的复共轭都等于自身。

**例 2.8（不可逆不等于纯）。** 二阶密度矩阵若不可逆，迹一排除了秩为零的可能，所以它必给出纯态。但在 $M_3(\mathbb C)$ 中，
$$
R=\operatorname{diag}(1/2,1/2,0)=\tfrac12 P_{e_1}+\tfrac12 P_{e_2}
$$
是不可逆的密度矩阵，秩却为二。由命题 2.7，它给出混合态；等式右侧就是一个由两个不同纯态组成的分解。可见，有一个方向的读数为零，并不足以证明态不可再拆。

## 2.4 同一个二阶混合态的两种配法

**例 2.9（两组方向，两套权重）。** 考虑 $D=\operatorname{diag}(3/4,1/4)$。它半正定、迹为一且秩为二，由命题 2.3 和 2.7，它给出一个混合态。沿标准基方向，立刻有
$$
D=\frac34 P_{e_1}+\frac14 P_{e_2}.
$$
这组分解用了两个正交方向，权重不相等。能不能改用相等的权重？可以让两个单位向量各自都有相同的坐标模方 $3/4$ 和 $1/4$，但让它们产生的非对角项符号相反。具体取
$$
u_\pm=\begin{pmatrix}\sqrt 3/2\\ \pm 1/2\end{pmatrix},
\qquad
P_{u_\pm}=\frac14\begin{pmatrix}3&\pm\sqrt 3\\ \pm\sqrt 3&1\end{pmatrix}.
$$
于是 $D=\frac12 P_{u_+}+\frac12 P_{u_-}$。由命题 2.7，这四个投影分别给出纯态。用迹表示把两组矩阵等式写成态的等式，就是
$$
\varphi_D
=\frac34\varphi_{P_{e_1}}+\frac14\varphi_{P_{e_2}}
=\frac12\varphi_{P_{u_+}}+\frac12\varphi_{P_{u_-}}.
$$

第二组不是把第一组交换一下：两个投影都带有非零的非对角项，而且 $u_+^*u_-=1/2$，两个方向并不正交。单独来看，它们会读到输入矩阵的非对角项；等权混合时，这部分贡献正好抵消。两组分解对每个 $A=(a_{ij})$ 都给出 $\frac34 a_{11}+\frac14 a_{22}$。所以，即使知道态在**所有**矩阵上的读数，能唯一找回的是密度矩阵，而不一定是组成它的纯态及其权重。

## 习题

[查看本章题解](SOLUTIONS.md#第二章)

<div data-mb-exercise="ch02-ex01">

**练习 2.1。** 设 $n\ge 2$。证明 $M_n(\mathbb C)$ 上的 $\varphi(A)=a_{11}$ 和 $\psi(A)=\operatorname{Tr}(A)/n$ 都是态。求它们的密度矩阵，判断它们是否为纯态，并把 $\psi$ 写成 $n$ 个纯态的等权混合。

</div>

<div data-mb-exercise="ch02-ex02">

**练习 2.2。** 设 $p\in\mathbb R$，$z\in\mathbb C$。在 $M_2(\mathbb C)$ 上定义
$$
\varphi_{p,z}(A)=p a_{11}+(1-p)a_{22}+z a_{12}+\overline z a_{21}.
$$
求它成为态的充要条件，并在这些参数中找出恰好给出纯态的参数。不要漏掉 $p=0$ 和 $p=1$。

</div>

<div data-mb-exercise="ch02-ex03">

**练习 2.3。** 设 $\varphi$ 是 $M_n(\mathbb C)$ 上的态。已知 $d_j=\varphi(P_{e_j})$，并且对每个 $i<j$，已知
$$
r_{ij}=\varphi\!\left(P_{(e_i+e_j)/\sqrt 2}\right),\qquad
s_{ij}=\varphi\!\left(P_{(e_i+\mathrm{i}e_j)/\sqrt 2}\right).
$$
用这些数写出 $\varphi$ 的密度矩阵的所有条目。

</div>

<div data-mb-exercise="ch02-ex04">

**练习 2.4。** 设 $H=H^*\in M_n(\mathbb C)$，最大特征值为 $m$。证明 $\varphi(H)$ 在所有态中取得的最大值是 $m$。用密度矩阵 $R$ 的像与 $H$ 的 $m$ 特征空间之间的关系，刻画哪些态取得最大值。当 $m$ 的特征空间为一维时，写出唯一取得最大值的态。

</div>

<div data-mb-exercise="ch02-ex05">

**练习 2.5。** 设 $0<p<1$，$D_p=\operatorname{diag}(p,1-p)$。分类形如 $D_p=tP_u+(1-t)P_v$ 的分解，其中 $0<t<1$，$u,v\in\mathbb C^2$ 都是单位向量。分类时不区分两项的次序，也不区分只差整体相位的向量。

（1）要求 $u^*v=0$。  
（2）要求 $t=1/2$，不预设 $u^*v=0$。

两问都要处理 $p=1/2$ 的情形。

</div>
