# 第三章　矩阵状态映射为何也能反过来作用于观测量

设想一台装置只保留二阶状态矩阵的两个对角元，把其余位置清零。若随后只问“系统处在第一个基本位置的概率是多少”，有无这一步，答案相同。若改测一个带有非对角元的观测量，处理前后的平均读数却未必相同。现在换一种安排：能不能跳过装置，在输入端改测另一个观测量，使每个输入状态都给出原来那个平均读数？这里的“反过来”不是把装置倒放。被清掉的矩阵元找不回来；能够往回送的，是关于输出状态的提问。状态和观测量通过迹给出一个数，这个数正是确定输入端提问的依据。

## 3.1 用迹把两端接起来

记 $M_d=M_d(\mathbb C)$，$I_d$ 为单位矩阵，$\operatorname{Tr}_d$ 为普通迹，不除以维数。$M_{m,n}$ 表示从 $\mathbb C^n$ 到 $\mathbb C^m$ 的矩阵。第 2.2 节说明，在整个复矩阵代数 $M_d$ 上，正且在 $I_d$ 上取值为一的复线性泛函，恰由半正定、迹为一的矩阵 $\rho$ 给出，取值为 $\omega_\rho(A)=\operatorname{Tr}_d(\rho A)$。当 $A=A^*$ 时，这就是观测量 $A$ 的平均值。

不同大小的矩阵也可以交换求迹。若 $U\in M_{m,n}$、$W\in M_{n,m}$，则
$$
\operatorname{Tr}_m(UW)
=\sum_{i=1}^m\sum_{j=1}^n U_{ij}W_{ji}
=\operatorname{Tr}_n(WU).
$$

**定义 3.1（迹对偶）。** 设 $n,m\ge 1$，$\Phi:M_n\to M_m$ 为复线性映射。若复线性映射 $\Phi^\vee:M_m\to M_n$ 对所有 $X\in M_n$、$A\in M_m$ 满足
$$
\operatorname{Tr}_m(\Phi(X)A)
=\operatorname{Tr}_n(X\Phi^\vee(A)),
\tag{3.1}
$$
就称它为 $\Phi$ 的迹对偶。这里的迹配对是双线性的，不对任一变量取共轭。

**命题 3.2（迹保持与保单位）。** 对任意正整数 $n,m$，每个复线性映射 $\Phi:M_n\to M_m$ 都有唯一的迹对偶。$\Phi$ 迹保持，即对所有 $X\in M_n$ 有 $\operatorname{Tr}_m(\Phi(X))=\operatorname{Tr}_n(X)$，当且仅当 $\Phi^\vee$ 保单位，即 $\Phi^\vee(I_m)=I_n$。

**证明。** 固定 $A$，式（3.1）的左边是整个 $M_n$ 上的复线性泛函。由第 2.1 节的迹表示，并用迹交换乘积的次序，它唯一写成 $X\mapsto\operatorname{Tr}_n(XB)$，其中 $B\in M_n$。令 $\Phi^\vee(A)=B$。左边随 $A$ 线性变化，表示矩阵的唯一性保证 $\Phi^\vee$ 也是线性的。

令 $A=I_m$。此时迹保持恰好意味着，对所有 $X\in M_n$，
$$
\operatorname{Tr}_n(X\Phi^\vee(I_m))=\operatorname{Tr}_n(XI_n).
$$
再由表示矩阵的唯一性，这等价于 $\Phi^\vee(I_m)=I_n$。反过来，把这个等式代回式（3.1），便得到迹保持。

若 $\Phi$ 把密度矩阵送到密度矩阵，式（3.1）说明，在输出端用 $\Phi(\rho)$ 计算 $A$ 的平均值，与在输入端用 $\rho$ 计算 $\Phi^\vee(A)$ 的平均值相同。即使只比较密度矩阵上的读数，两个自伴的候选观测量也不能不同。设它们的差为 $D=D^*$。有限维谱定理给出 $D$ 的一组正交归一特征向量。对其中任一向量 $x$，用密度矩阵 $xx^*$ 比较读数，得到 $x^*Dx=0$。因此每个特征值都为零，$D=0$。

## 3.2 单独处理没问题，和别的系统一起呢？

若另一个大小为 $k$ 的系统不动，联合矩阵可写成 $k\times k$ 个 $n\times n$ 的块。只处理第二个系统，就是对每一个块应用 $\Phi$。这些块各自未必是状态矩阵；这时要检查的是整个输出矩阵是否仍然半正定。

**定义 3.3（完全正与信道）。** 设 $n,m\ge 1$，$\Phi:M_n\to M_m$ 为复线性映射。若对每个正整数 $k$ 和每个半正定矩阵 $Y=[Y_{ab}]\in M_k\otimes M_n$，逐块作用所得的矩阵
$$
(\operatorname{id}_k\otimes\Phi)(Y)=[\Phi(Y_{ab})]\in M_k\otimes M_m
$$
仍然半正定，就称 $\Phi$ **完全正**。只要求 $k=1$ 时成立，称为**正**。完全正且迹保持的映射称为**信道**。

信道作用于联合状态时也保持迹：联合矩阵的迹是所有对角块的迹之和，而每个对角块的迹都不变。完全正性再保证输出半正定，所以联合状态仍是密度矩阵。

**例 3.4（单独看没有问题的转置）。** 转置 $T:M_2\to M_2$，$T(X)=X^{\mathsf T}$，是正的且迹保持，却不完全正。事实上，若 $X\ge 0$，则 $X^{\mathsf T}=\overline X$，并且对任意向量 $x$，
$$
x^*X^{\mathsf T}x=\overline{(\overline x)^*X\overline x}\ge 0.
$$
转置不改对角元，因而不改迹。

记 $e_i$ 为标准基向量，$E_{ij}=e_i e_j^*$ 为矩阵单位。取 $\Omega_2=e_1\otimes e_1+e_2\otimes e_2$，则 $\Omega_2\Omega_2^*\ge 0$，但
$$
(\operatorname{id}_2\otimes T)(\Omega_2\Omega_2^*)
=\sum_{i,j=1}^2 E_{ij}\otimes E_{ji}.
$$
右边把 $e_a\otimes e_b$ 送到 $e_b\otimes e_a$，因此把单位向量 $(e_1\otimes e_2-e_2\otimes e_1)/\sqrt 2$ 送到它的相反向量。它有特征值 $-1$，不是半正定矩阵。若把输入除以 $2$，便得到一个迹为一的联合状态；输出仍有负特征值。

## 3.3 从一个块矩阵读出 Kraus 算子

转置的反例只用了一个联合输入。事实上，用同样方式把所有矩阵单位装进一个块矩阵，就能一次判定完全正性。

**定义 3.5（Choi 矩阵）。** 对正整数 $n,m$ 和复线性映射 $\Phi:M_n\to M_m$，用输入端的标准矩阵单位定义
$$
C_\Phi=\sum_{a,b=1}^n E_{ab}\otimes\Phi(E_{ab})\in M_n\otimes M_m.
$$
它的第 $(a,b)$ 块就是 $\Phi(E_{ab})$，这里不作归一化。

**定理 3.6（Kraus 形式与最少项数）。** 设 $n,m\ge 1$，$\Phi:M_n\to M_m$ 为复线性映射。以下条件等价：

1. $\Phi$ 完全正。
2. $C_\Phi\ge 0$。
3. 存在有限族 $K_1,\ldots,K_s\in M_{m,n}$，对每个 $X\in M_n$ 都有
   $$
   \Phi(X)=\sum_{j=1}^s K_j X K_j^*.
   \tag{3.2}
   $$

式（3.2）称为 Kraus 形式。允许空族，空和表示零映射。对任一这样的族，$\operatorname{rank}C_\Phi=\dim\operatorname{span}\{K_1,\ldots,K_s\}$，而最少项数为 $\operatorname{rank}C_\Phi$。此外，
$$
\Phi^\vee(A)=\sum_{j=1}^s K_j^*A K_j\quad(A\in M_m),
\qquad
\Phi\text{ 迹保持}\ \Longleftrightarrow\ \sum_{j=1}^s K_j^*K_j=I_n.
$$

**证明。** 令 $\Omega_n=\sum_{a=1}^n e_a\otimes e_a$。展开外积可得
$$
C_\Phi=(\operatorname{id}_n\otimes\Phi)(\Omega_n\Omega_n^*).
$$
因此完全正性在 $k=n$ 的情形给出 $C_\Phi\ge 0$。

若 $C_\Phi\ge 0$，有限维谱定理把它写成 $\sum_{j=1}^r v_jv_j^*$，其中 $r=\operatorname{rank}C_\Phi$，$v_j$ 是把单位特征向量乘以对应正特征值的平方根所得。把 $v_j$ 按第一因子拆开，写成 $\sum_a e_a\otimes w_{ja}$，再令 $K_je_a=w_{ja}$。比较第 $(a,b)$ 块，得到
$$
\Phi(E_{ab})=\sum_{j=1}^r w_{ja}w_{jb}^*=\sum_{j=1}^r K_j E_{ab} K_j^*.
$$
矩阵单位张成 $M_n$，所以式（3.2）对所有 $X$ 成立。若 $r=0$，各块都为零，得到的正是零映射。

反过来，若式（3.2）成立，则对任意 $k\ge 1$ 和 $Y\ge 0$，逐块计算给出
$$
(\operatorname{id}_k\otimes\Phi)(Y)
=\sum_j (I_k\otimes K_j)Y(I_k\otimes K_j)^*.
$$
每一项在向量 $z$ 上的二次型，都是 $Y$ 在向量 $(I_k\otimes K_j)^*z$ 上的二次型，因而非负。这证明了完全正性。

对任一 Kraus 族，把 $v_j=\sum_a e_a\otimes K_je_a$ 排成矩阵 $W$ 的各列。同样的块计算给出 $C_\Phi=WW^*$。由 $z^*WW^*z=\|W^*z\|^2$，可知 $\ker C_\Phi=\ker W^*$，所以 $C_\Phi$ 的秩就是这些列张成的空间的维数。$K_j$ 与 $v_j$ 之间的转换是线性可逆的，故这个秩也是 Kraus 矩阵张成空间的维数。任何表示至少需要这么多项，前面的谱分解恰好用了这么多项。

最后，交换矩形矩阵乘积的求迹次序，得到
$$
\operatorname{Tr}_m(K_j X K_j^*A)=\operatorname{Tr}_n(XK_j^*A K_j).
$$
求和后，命题 3.2 的唯一性给出对偶公式；在公式中取 $A=I_m$，再用该命题的迹保持判据，即得所需等价关系。

同一组矩阵在两个方向上调换了乘法的位置。对偶仍是完全正的，因为它也有 Kraus 形式；特别是，它把自伴矩阵送到自伴矩阵。不过，最少项数确定，并不意味着各项确定。甚至可以把任意一项的 $K$ 换成两个 $K/\sqrt 2$，和式仍不变。

## 3.4 把 Kraus 指标放进最小环境

和式里的指标可以看成一个额外因子的基标号。先把各项放在不同的基方向上，再只保留输出一侧，就能得到原来的和式。

**定义 3.7（部分迹）。** 设 $m\ge 1$，$\mathcal E$ 为带正交归一基 $f_1,\ldots,f_d$ 的有限维复内积空间，$d\ge 1$。对 $\mathbb C^m\otimes\mathcal E$ 上的任意矩阵 $Z$，写成
$$
Z=\sum_{j,\ell=1}^d Z_{j\ell}\otimes f_j f_\ell^*,\qquad Z_{j\ell}\in M_m.
$$
定义对 $\mathcal E$ 的部分迹为 $\operatorname{Tr}_{\mathcal E}(Z)=\sum_j Z_{jj}$。这个定义不依赖所选基：在简单张量 $B\otimes D$ 上，它给出 $\operatorname{Tr}(D)B$，只用到 $D$ 的普通迹；而简单张量张成全部矩阵。

**命题 3.8（最小环境的等距展开）。** 设 $n,m\ge 1$，$\Phi:M_n\to M_m$ 是信道，令 $r=\operatorname{rank}C_\Phi$。则 $r\ge 1$，并存在等距映射 $V:\mathbb C^n\to\mathbb C^m\otimes\mathbb C^r$，即 $V^*V=I_n$，使得对所有 $X\in M_n$、$A\in M_m$，
$$
\Phi(X)=\operatorname{Tr}_{\mathbb C^r}(VXV^*),
\qquad
\Phi^\vee(A)=V^*(A\otimes I_r)V.
\tag{3.3}
$$
在所有能用式（3.3）的第一式表示 $\Phi$ 的有限维环境中，最小维数为 $r$。

**证明。** 零映射不保持 $E_{11}$ 的迹，所以 $\Phi$ 非零，由定理 3.6 可知 $r\ge 1$。取该定理给出的 $r$ 项 Kraus 族，令
$$
Vx=\sum_{j=1}^r K_jx\otimes f_j,
$$
其中 $f_1,\ldots,f_r$ 为环境的正交归一基。基向量的正交性给出 $V^*V=\sum_j K_j^*K_j=I_n$，最后一个等号来自定理 3.6 的迹保持判据。展开矩阵乘积，
$$
VXV^*=\sum_{j,\ell}K_j X K_\ell^*\otimes f_j f_\ell^*.
$$
按定义 3.7 取部分迹，只留下 $j=\ell$ 的项，得到 $\Phi(X)$。另一方面，$V^*(y\otimes f_j)=K_j^*y$，故 $V^*(A\otimes I_r)V=\sum_j K_j^*A K_j$，这正是定理 3.6 给出的对偶。

若另一个维数为 $d$ 的环境给出展开，取它的正交归一基 $g_1,\ldots,g_d$，把相应映射写成 $Ux=\sum_j L_jx\otimes g_j$。同样展开并取部分迹，就得到 $\Phi(X)=\sum_{j=1}^d L_jXL_j^*$。定理 3.6 的最少项数结论给出 $d\ge r$。因此上面构造的环境已经最小。

## 3.5 两种二阶信道

**例 3.9（只抹去非对角元）。** 令 $P_1=E_{11}$、$P_2=E_{22}$。对 $X=[x_{ij}]\in M_2$ 定义
$$
\Delta(X)=P_1XP_1+P_2XP_2
=\begin{pmatrix}x_{11}&0\\0&x_{22}\end{pmatrix}.
$$
因为 $\sum_j P_j^*P_j=I_2$，由定理 3.6，$\Delta$ 是信道，且 $\Delta^\vee(A)=\Delta(A)$。例如，输出端的观测量 $E_{12}+E_{21}$ 拉回后为零，说明它在这台装置之后的平均读数总是零，并不说明输入的非对角元本来就是零。

$P_1,P_2$ 线性无关，故最小环境维数为二，命题 3.8 的展开在这里就是 $Ve_j=e_j\otimes f_j$。另取 $(P_1+P_2)/\sqrt 2$ 和 $(P_1-P_2)/\sqrt 2$，展开两项可见交叉项相消，仍得到同一个 $\Delta$。这也是一个最少项表示。

**例 3.10（从第二格向第一格转移）。** 对 $0\le p\le 1$，令 $s=\sqrt{1-p}$，取
$$
K_1=\begin{pmatrix}1&0\\0&s\end{pmatrix},
\qquad
K_2=\begin{pmatrix}0&\sqrt p\\0&0\end{pmatrix}.
$$
两项的 $K_j^*K_j$ 分别为 $\operatorname{diag}(1,1-p)$ 和 $\operatorname{diag}(0,p)$。因此它们按定理 3.6 定义一个信道 $\Phi_p:M_2\to M_2$。对任意 $X=[x_{ij}]$、$A=[a_{ij}]$，乘开两个方向的公式得到
$$
\begin{aligned}
\Phi_p(X)&=\begin{pmatrix}
x_{11}+p x_{22}&s x_{12}\\
s x_{21}&(1-p)x_{22}
\end{pmatrix},\\
\Phi_p^\vee(A)&=\begin{pmatrix}
a_{11}&s a_{12}\\
s a_{21}&(1-p)a_{22}+p a_{11}
\end{pmatrix}.
\end{aligned}
$$
若在输出端问“是否在第一格”，输入端对应的矩阵就是 $E_{11}+pE_{22}$。当 $0<p<1$ 时，它不是投影，但给出的平均值恰是输出的第一格概率 $x_{11}+p x_{22}$。此外，$\Phi_p^\vee(I_2)=I_2$，而 $p>0$ 时 $\Phi_p(I_2)=\operatorname{diag}(1+p,1-p)\ne I_2$。保单位的是对偶，不必是正向信道。

当 $p=0$ 时，$\Phi_0$ 是恒等映射，只需一维环境。当 $0<p\le 1$ 时，两项线性无关：$K_1$ 的左上元为一，$K_2$ 的右上元非零而其余各元为零。定理 3.6 和命题 3.8 给出最小环境维数二，相应的展开为
$$
Ve_1=e_1\otimes f_1,\qquad
Ve_2=s e_2\otimes f_1+\sqrt p\,e_1\otimes f_2.
$$
在端点 $p=1$，输出变成 $\operatorname{Tr}_2(X)E_{11}$，但最小环境维数仍为二。

## 习题

[查看本章题解](SOLUTIONS.md#第三章)

<div data-mb-exercise="ch03-ex01">

**练习 3.1（截取与补回）。** 令 $J:\mathbb C^2\to\mathbb C^3$ 为 $J(x_1,x_2)=(x_1,x_2,0)$。对 $X=[x_{ij}]\in M_3$，定义 $\Phi(X)=J^*XJ$ 与 $\Psi(X)=J^*XJ+x_{33}E_{11}^{(2)}$，其中 $E_{ij}^{(d)}$ 表示 $M_d$ 的矩阵单位。求两个映射的迹对偶，判断哪一个是信道，并用一个输入密度矩阵说明两者的差别。

</div>

<div data-mb-exercise="ch03-ex02">

**练习 3.2（复合时的顺序）。** 对正整数 $n,m,d$ 和复线性映射 $\Phi:M_n\to M_m$、$\Psi:M_m\to M_d$，证明 $(\Psi\circ\Phi)^\vee=\Phi^\vee\circ\Psi^\vee$。再利用这个等式和例 3.10 的对偶公式，求出任意 $p,q\in[0,1]$ 时使 $\Phi_q\circ\Phi_p=\Phi_r$ 的参数 $r$。

</div>

<div data-mb-exercise="ch03-ex03">

**练习 3.3（转置还差多少才能成为信道）。** 对 $t\in[0,1]$ 定义
$$
L_t(X)=(1-t)\operatorname{Tr}_2(X)\frac{I_2}{2}+tX^{\mathsf T}\qquad(X\in M_2).
$$
证明每个 $L_t$ 都正且迹保持。求出它成为信道的参数范围，以及在该范围内的最小环境维数。在仍为信道的最大 $t$ 处，写出一个最少项 Kraus 族。

</div>

<div data-mb-exercise="ch03-ex04">

**练习 3.4（不论输入，准备同一个态）。** 设 $n,m\ge 1$，固定 $M_m$ 中的密度矩阵 $\sigma$。对 $X\in M_n$ 定义 $R_\sigma(X)=\operatorname{Tr}_n(X)\sigma$。证明 $R_\sigma$ 是信道，求其迹对偶与最小环境维数，并用 $\sigma$ 的谱分解写出一个最小环境的等距展开。

</div>

<div data-mb-exercise="ch03-ex05">

**练习 3.5（两组最少项之间的关系）。** 设 $\Phi:M_n\to M_m$ 是非零完全正映射，$K_1,\ldots,K_r$ 与 $L_1,\ldots,L_r$ 是它的两组最少项 Kraus 族。证明存在一个 $r\times r$ 酉矩阵 $G$，使得对每个 $j$ 都有 $L_j=\sum_i K_iG_{ij}$。反过来，证明用任意这样的酉矩阵混合一组最少项 Kraus 族，仍得到同一个映射的最少项表示。提示：使用定理 3.6 证明中的列矩阵。

</div>
