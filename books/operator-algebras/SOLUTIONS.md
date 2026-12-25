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

## 第二章

<div data-mb-solution="ch02-ex01-answer" data-mb-for="ch02-ex01">

**练习 2.1 题解。** 由式 (2.1)，$\operatorname{Tr}(P_{e_1}A)=e_1^*Ae_1=a_{11}$。而 $\operatorname{Tr}((I_n/n)A)=\operatorname{Tr}(A)/n$。因此由命题 2.1，两个迹表示矩阵分别是 $P_{e_1}$ 和 $I_n/n$。

这两个矩阵都自伴，二次型分别为 $|e_1^*x|^2$ 和 $x^*x/n$，迹都为一。由命题 2.3，它们是密度矩阵，两个泛函都是态。$P_{e_1}$ 的秩为一，$I_n/n$ 的秩为 $n\ge 2$，故由命题 2.7，$\varphi$ 是纯态，$\psi$ 是混合态。由 $I_n=\sum_{j=1}^n P_{e_j}$ 得
$$
\psi=\frac1n\sum_{j=1}^n \varphi_{P_{e_j}},
$$
其中每个 $\varphi_{P_{e_j}}$ 都是纯态。

</div>

<div data-mb-solution="ch02-ex02-answer" data-mb-for="ch02-ex02">

**练习 2.2 题解。** 由命题 2.1，迹表示矩阵是
$$
R=\begin{pmatrix}p&\overline z\\ z&1-p\end{pmatrix}.
$$
它总是自伴且迹为一。由命题 2.3，只需判断 $R$ 何时半正定。用 $e_1,e_2$ 检验二次型，得到必要条件 $0\le p\le 1$。

若 $p=0$ 且 $R\ge 0$，则 $e_1^*Re_1=0$，由式 (2.2) 得 $Re_1=0$，所以 $z=0$。若 $p=1$，用 $e_2$ 同样得到 $z=0$。反过来，在这两个端点取 $z=0$，矩阵分别为 $P_{e_2}$ 和 $P_{e_1}$，都是密度矩阵。

若 $0<p<1$，对任意 $x,y\in\mathbb C$，配方得到
$$
\begin{pmatrix}\overline x&\overline y\end{pmatrix}
R\begin{pmatrix}x\\y\end{pmatrix}
=p\left|x+\frac{\overline z}{p}y\right|^2+
\left(1-p-\frac{|z|^2}{p}\right)|y|^2.
$$
若第二项的系数非负，则整个二次型非负；若该系数为负，取 $y=1$、$x=-\overline z/p$，便得到负值。因此，包括两个端点在内，成为态的充要条件是
$$
0\le p\le 1,\qquad |z|^2\le p(1-p).
$$
在这些参数中，$R$ 不可能为零，因为它的迹为一。二阶非零矩阵秩为一当且仅当行列式为零。这里 $\det R=p(1-p)-|z|^2$，故由命题 2.7，纯态恰好对应 $|z|^2=p(1-p)$，包括上述两个端点。

</div>

<div data-mb-solution="ch02-ex03-answer" data-mb-for="ch02-ex03">

**练习 2.3 题解。** 设 $R$ 是 $\varphi$ 的密度矩阵。由命题 2.3 和式 (2.1)，对任意单位向量 $w$ 有 $\varphi(P_w)=w^*Rw$，所以 $R_{jj}=d_j$。又因为 $R_{ji}=\overline{R_{ij}}$，对每个 $i<j$ 展开两个二次型可得
$$
\begin{aligned}
r_{ij}
&=\tfrac12(d_i+d_j+R_{ij}+R_{ji})
=\tfrac12(d_i+d_j)+\operatorname{Re}R_{ij},\\
s_{ij}
&=\tfrac12(d_i+d_j+\mathrm{i}R_{ij}-\mathrm{i}R_{ji})
=\tfrac12(d_i+d_j)-\operatorname{Im}R_{ij}.
\end{aligned}
$$
因此
$$
R_{ij}=r_{ij}-\frac{d_i+d_j}{2}
+\mathrm{i}\left(\frac{d_i+d_j}{2}-s_{ij}\right)
\qquad (i<j).
$$
下三角的条目由 $R_{ji}=\overline{R_{ij}}$ 确定。一阶情形没有非对角条目，只需 $R_{11}=d_1$。

</div>

<div data-mb-solution="ch02-ex04-answer" data-mb-for="ch02-ex04">

**练习 2.4 题解。** 由本章所引的有限维谱定理，取 $H$ 的标准正交特征基 $w_1,\ldots,w_n$，对应特征值为 $\mu_1,\ldots,\mu_n$。给定一个态 $\varphi$，设其密度矩阵为 $R$。由命题 2.3 和式 (2.1)，
$$
\alpha_j=\varphi(P_{w_j})=w_j^*Rw_j\ge 0,\qquad
\sum_j\alpha_j=\varphi(I_n)=1.
$$
因此 $\varphi(H)=\sum_j\mu_j\alpha_j\le m$。取任一满足 $Hu=mu$ 的单位向量 $u$，则由命题 2.7 和式 (2.1)，纯态 $\varphi_{P_u}$ 在 $H$ 上取值 $u^*Hu=m$，所以上界确实取得。

记 $V_m=\ker(H-mI_n)$。因为
$$
m-\varphi(H)=\sum_j(m-\mu_j)\alpha_j,
$$
等号成立当且仅当 $\alpha_j=0$ 对所有 $\mu_j<m$ 的下标成立。由式 (2.2)，这等价于 $Rw_j=0$ 对这些下标成立，也就是 $R$ 在 $V_m^\perp$ 上为零。由 $R=R^*$，这又等价于 $R$ 的像包含在 $V_m$ 中：对任意 $v\in V_m^\perp$ 和 $x\in\mathbb C^n$，有 $v^*Rx=(Rv)^*x$，所以一边恒为零正好等价于另一边恒为零。

若 $V_m=\mathbb C u$，其中 $u$ 为单位向量，则达到最大值的密度矩阵在 $u^\perp$ 上为零，并把 $u$ 送到 $u$ 的标量倍数，故为 $P_u$ 的标量倍数。迹一迫使这个倍数为一。因此唯一取得最大值的态是 $A\mapsto u^*Au$。若 $H=mI_n$，则 $V_m=\mathbb C^n$，每个态都取得最大值。

</div>

<div data-mb-solution="ch02-ex05-answer" data-mb-for="ch02-ex05">

**练习 2.5 题解。** 整体相位不影响投影，因为 $P_{\eta u}=|\eta|^2P_u=P_u$ 对每个 $|\eta|=1$ 成立。反过来，两个单位向量若给出同一投影，就张成同一条直线，因此只差整体相位。

（1）若 $u^*v=0$，将分解等式分别作用在 $u,v$ 上，得到 $D_pu=tu$、$D_pv=(1-t)v$。当 $p\ne 1/2$ 时，两个特征值互异，各自的特征空间就是 $\mathbb C e_1$ 和 $\mathbb C e_2$。因此忽略次序和相位后，唯一的分解是
$$
D_p=pP_{e_1}+(1-p)P_{e_2}.
$$
当 $p=1/2$ 时，$D_pu=tu$ 迫使 $t=1/2$；反过来，任一标准正交基 $u,v$ 都满足 $P_u+P_v=I_2$，因而给出等权分解。

（2）当 $p=1/2$ 时，等权分解要求 $P_v=I_2-P_u$。作用在 $u$ 上得到 $P_vu=0$，也就是 $v^*u=0$。因此恰好还是第（1）问中的标准正交基分解。

现在设 $p\ne 1/2$。写
$$
P_u=\begin{pmatrix}r&c\\\overline c&1-r\end{pmatrix},
$$
其中 $r=|u_1|^2$、$c=u_1\overline{u_2}$，故 $|c|^2=r(1-r)$。由 $P_v=2D_p-P_u$ 和 $P_v$ 的秩为一，
$$
0=\det P_v
=(2p-r)(1-2p+r)-r(1-r)
=(4p-2)(r-p).
$$
所以 $r=p$。由于 $0<p<1$，可以调整整体相位，使 $u$ 的第一坐标为正实数。这时对某个 $\theta\in\mathbb R$，
$$
u=\begin{pmatrix}\sqrt p\\ e^{\mathrm{i}\theta}\sqrt{1-p}\end{pmatrix}.
$$
$P_v=2D_p-P_u$ 保持这两个对角元，只反转非对角元的符号。因此可取
$$
v=\begin{pmatrix}\sqrt p\\ -e^{\mathrm{i}\theta}\sqrt{1-p}\end{pmatrix}.
$$
反过来，这两个向量对任意 $\theta$ 都是单位向量，且两个投影的平均正是 $D_p$。它们的内积为 $2p-1\ne 0$。第一坐标固定为正实数后，向量的整体相位已确定，交换两项恰好把 $\theta$ 改变 $\pi$；所以在不计次序时，这些分解由 $\theta$ 模 $\pi$ 分类。

</div>

## 第三章

<div data-mb-solution="ch03-ex01-answer" data-mb-for="ch03-ex01">

**练习 3.1 题解。** $\Phi$ 有一个 Kraus 矩阵 $J^*\in M_{2,3}$。由定理 3.6，它完全正，且对 $A=[a_{ij}]\in M_2$，
$$
\Phi^\vee(A)=JAJ^*=\begin{pmatrix}
a_{11}&a_{12}&0\\
a_{21}&a_{22}&0\\
0&0&0
\end{pmatrix}.
$$
因此 $\Phi^\vee(I_2)=\operatorname{diag}(1,1,0)\ne I_3$，由命题 3.2，$\Phi$ 不保持迹。

令 $B:\mathbb C^3\to\mathbb C^2$ 为 $B(x_1,x_2,x_3)=(x_3,0)$。则 $BXB^*=x_{33}E_{11}^{(2)}$，所以 $\Psi$ 的两个 Kraus 矩阵为 $J^*$ 和 $B$。由 $JJ^*+B^*B=I_3$，定理 3.6 给出 $\Psi$ 是信道，且
$$
\Psi^\vee(A)=JAJ^*+B^*AB
=\begin{pmatrix}
a_{11}&a_{12}&0\\
a_{21}&a_{22}&0\\
0&0&a_{11}
\end{pmatrix}.
$$
取输入密度矩阵 $E_{33}^{(3)}$。$\Phi$ 将它送到零矩阵，丢掉了全部的迹；$\Psi$ 将它送到 $E_{11}^{(2)}$，把第三格的权重转到了输出的第一格。

</div>

<div data-mb-solution="ch03-ex02-answer" data-mb-for="ch03-ex02">

**练习 3.2 题解。** 对任意 $X\in M_n$、$A\in M_d$，两次使用式（3.1）得到
$$
\operatorname{Tr}_d(\Psi(\Phi(X))A)
=\operatorname{Tr}_m(\Phi(X)\Psi^\vee(A))
=\operatorname{Tr}_n(X\Phi^\vee(\Psi^\vee(A))).
$$
命题 3.2 的唯一性给出 $(\Psi\circ\Phi)^\vee=\Phi^\vee\circ\Psi^\vee$。

在例 3.10 中，$\Phi_p^\vee(E_{11})=E_{11}+pE_{22}$，$\Phi_p^\vee(E_{22})=(1-p)E_{22}$。因此
$$
\Phi_p^\vee\bigl(\Phi_q^\vee(E_{11})\bigr)
=E_{11}+\bigl[p+q(1-p)\bigr]E_{22}.
$$
令 $r=p+q-pq$，则 $1-r=(1-p)(1-q)$，故 $r\in[0,1]$。复合对偶保单位，所以它在 $E_{22}=I_2-E_{11}$ 上的值为 $(1-r)E_{22}$。在 $E_{12}$ 和 $E_{21}$ 上，复合对偶乘以 $\sqrt{1-p}\sqrt{1-q}=\sqrt{1-r}$。于是它和 $\Phi_r^\vee$ 在四个矩阵单位上都相同。由式（3.1）及迹配对的非退化性，对偶相同的两个正向映射也相同。这个 $r$ 由 $E_{11}$ 拉回后的右下元唯一确定。

</div>

<div data-mb-solution="ch03-ex03-answer" data-mb-for="ch03-ex03">

**练习 3.3 题解。** 映射 $X\mapsto\operatorname{Tr}_2(X)I_2/2$ 是正的，因为半正定矩阵的迹非负；它也保持迹，因为 $\operatorname{Tr}_2(I_2/2)=1$。转置由例 3.4 具有这两个性质，因此它们以 $1-t,t$ 为权重的组合也正且迹保持。

记 $F(e_a\otimes e_b)=e_b\otimes e_a$。由 $\operatorname{Tr}_2(E_{ab})=\delta_{ab}$ 和例 3.4 的计算，
$$
C_{L_t}=\frac{1-t}{2}I_4+tF.
$$
$F$ 在 $e_1\otimes e_1$、$e_2\otimes e_2$ 和 $(e_1\otimes e_2+e_2\otimes e_1)/\sqrt 2$ 上取特征值 $1$，在 $(e_1\otimes e_2-e_2\otimes e_1)/\sqrt 2$ 上取特征值 $-1$。这四个向量构成正交归一基。因此 $C_{L_t}$ 的特征值为三个 $(1+t)/2$ 和一个 $(1-3t)/2$。由定理 3.6，$L_t$ 成为信道恰当 $0\le t\le 1/3$。由命题 3.8，最小环境维数在 $0\le t<1/3$ 时为四，在 $t=1/3$ 时为三。

当 $t=1/3$ 时，三个正特征值都为 $2/3$。按定理 3.6 的构造，把相应的单位特征向量乘以 $\sqrt{2/3}$，再按列还原为矩阵，得到
$$
\sqrt{\frac23}E_{11},\qquad
\sqrt{\frac23}E_{22},\qquad
\frac{E_{12}+E_{21}}{\sqrt 3}.
$$
它们给出的 Choi 矩阵正是 $C_{L_{1/3}}$，所以给出所求的三项表示。

</div>

<div data-mb-solution="ch03-ex04-answer" data-mb-for="ch03-ex04">

**练习 3.4 题解。** 由 $\operatorname{Tr}_m(\sigma)=1$，$R_\sigma$ 保持迹。它的 Choi 矩阵为
$$
C_{R_\sigma}=\sum_{a,b} E_{ab}\otimes\operatorname{Tr}_n(E_{ab})\sigma
=I_n\otimes\sigma.
$$
这是以 $\sigma$ 为对角块的半正定矩阵。由定理 3.6，$R_\sigma$ 完全正。记 $s=\operatorname{rank}\sigma$，则 $C_{R_\sigma}$ 的秩是 $ns$，故命题 3.8 给出的最小环境维数是 $ns$。另一方面，
$$
\operatorname{Tr}_m(R_\sigma(X)A)
=\operatorname{Tr}_n(X)\operatorname{Tr}_m(\sigma A),
$$
所以由式（3.1）及其唯一性，$R_\sigma^\vee(A)=\operatorname{Tr}_m(\sigma A)I_n$。

写 $\sigma=\sum_{\alpha=1}^s\lambda_\alpha u_\alpha u_\alpha^*$，其中 $u_\alpha$ 正交归一，$\lambda_\alpha>0$ 且 $\sum_\alpha\lambda_\alpha=1$。取 $K_{\alpha i}=\sqrt{\lambda_\alpha}\,u_\alpha e_i^*$，其中 $1\le i\le n$。则
$$
\sum_{\alpha,i}K_{\alpha i}XK_{\alpha i}^*
=\sum_{\alpha,i}\lambda_\alpha x_{ii}u_\alpha u_\alpha^*
=R_\sigma(X),
\qquad
\sum_{\alpha,i}K_{\alpha i}^*K_{\alpha i}=I_n.
$$
在 $\mathbb C^{ns}$ 中取按 $(\alpha,i)$ 编号的正交归一基 $f_{\alpha i}$。依命题 3.8，所求等距映射为
$$
Vx=\sum_{\alpha,i}\sqrt{\lambda_\alpha}(e_i^*x)\,u_\alpha\otimes f_{\alpha i}.
$$
它满足 $V^*V=I_n$，且取环境部分迹后恰留下上面的 Kraus 和式。

</div>

<div data-mb-solution="ch03-ex05-answer" data-mb-for="ch03-ex05">

**练习 3.5 题解。** 记 $W_K,W_L$ 为两组 Kraus 矩阵按定理 3.6 的方式转换成列向量后得到的矩阵。该定理给出
$$
W_KW_K^*=C_\Phi=W_LW_L^*,\qquad \operatorname{rank}C_\Phi=r.
$$
两矩阵都有 $r$ 列，且各自的列线性无关。又因为 $\ker W_K^*=\ker C_\Phi=\ker W_L^*$，它们的列空间都是 $\ker C_\Phi$ 的正交补。因此 $W_L$ 的每一列都能唯一地用 $W_K$ 的列表示，得到一个 $r\times r$ 矩阵 $G$，使 $W_L=W_KG$。

$W_K^*W_K$ 可逆，因为对非零 $x\in\mathbb C^r$，有 $x^*W_K^*W_Kx=\|W_Kx\|^2>0$。令 $D=(W_K^*W_K)^{-1}W_K^*$，则 $DW_K=I_r$。把
$$
W_KW_K^*=W_KGG^*W_K^*
$$
左乘 $D$、右乘 $D^*$，得到 $GG^*=I_r$。由于 $G$ 是方阵，它可逆且 $G^{-1}=G^*$，故为酉矩阵。按列还原矩阵，便有 $L_j=\sum_i K_iG_{ij}$。

反过来，若 $G$ 是任意 $r\times r$ 酉矩阵，用上述公式定义 $L_j$，就有 $W_L=W_KG$，从而 $W_LW_L^*=W_KW_K^*$。两组矩阵给出的 Choi 矩阵相同，所以在每个矩阵单位上给出的像相同，因而给出同一个映射。新表示仍有 $r=\operatorname{rank}C_\Phi$ 项，由定理 3.6 仍是最少项表示。

</div>

## 第四章

<div data-mb-solution="ch04-ex01-answer" data-mb-for="ch04-ex01">

**练习 4.1 解。** 坐标投影满足 $P_SP_T=P_TP_S=P_{S\cap T}$，其中空集对应零投影。于是
$$
E_{\mathscr P}(E_{\mathscr Q}(X))
=\sum_{S\in\mathscr P,\ T\in\mathscr Q} P_{S\cap T}X P_{S\cap T}.
$$
每个坐标只属于 $\mathscr P$ 的一组和 $\mathscr Q$ 的一组，所以这些非空交集两两不交，而且覆盖全部坐标。上式就是 $E_{\mathscr R}(X)$。交换两划分的次序得到同一个和。

对任何划分，压缩保留同组的行列位置，令异组位置为零。任何已在异组位置取零的矩阵又会被压缩固定，所以这些矩阵恰构成值域。因此，一个矩阵同时属于前两种压缩的值域，当且仅当每个非零条目的行、列指标在两个划分中都同组，也就是在 $\mathscr R$ 中同组。这给出值域等式。

题中的 $\mathscr R$ 为 $\{\{1,3\},\{2\},\{4\},\{5\}\}$，所以保留的非对角位置只有 $(1,3)$ 和 $(3,1)$。

</div>

<div data-mb-solution="ch04-ex02-answer" data-mb-for="ch04-ex02">

**练习 4.2 解。** 对每个 $B\in\mathcal B$，有 $B^*\in\mathcal B$，故由给定的左侧等式及保迹性，
$$
\operatorname{Tr}(B^*T(X))
=\operatorname{Tr}(T(B^*X))
=\operatorname{Tr}(B^*X).
$$
命题 4.2 的保迹性与双模性给出同样的等式 $\operatorname{Tr}(B^*E(X))=\operatorname{Tr}(B^*X)$。两式相减，有 $\operatorname{Tr}(B^*(T(X)-E(X)))=0$。由于两映射都取值于 $\mathcal B$，可以取 $B=T(X)-E(X)$，从而 $\|T(X)-E(X)\|_F^2=0$。这对每个 $X\in M_n$ 都成立，所以 $T=E$。

</div>

<div data-mb-solution="ch04-ex03-answer" data-mb-for="ch04-ex03">

**练习 4.3 解。** 该配对对第一变量共轭线性，对第二变量线性。由 $H^*=H$ 和迹的循环性，
$$
\overline{\operatorname{Tr}(HY^*X)}
=\operatorname{Tr}(X^*YH)
=\operatorname{Tr}(HX^*Y).
$$
若 $e_1,\ldots,e_n$ 是标准基，则
$$
\operatorname{Tr}(HX^*X)
=\operatorname{Tr}(XHX^*)
=\sum_{j=1}^n (X^*e_j)^*H(X^*e_j).
$$
每项都非负。若 $X\ne 0$，至少一个 $X^*e_j\ne 0$，相应项严格为正。这就验证了内积的正定性。

若 $H\in\mathcal B$，对任意 $D\in\mathcal B$ 都有 $DH\in\mathcal B$。由命题 4.3 的 Frobenius 正交性，
$$
\langle D,X-E(X)\rangle_H
=\langle DH,X-E(X)\rangle_F
=0.
$$
又因 $E(X)\in\mathcal B$，$E$ 就是加权内积下的正交投影。

反过来，设 $E$ 是加权内积下的正交投影，令 $W=H-E(H)$。由命题 4.2 的伴随等式，$W=W^*$。由于 $I_n\in\mathcal B$，加权正交性给出 $\langle I_n,W\rangle_H=\operatorname{Tr}(HW)=0$。另一方面，命题 4.3 给出 $\langle E(H),W\rangle_F=0$；$E(H)$ 自伴，所以这就是 $\operatorname{Tr}(E(H)W)=0$。两式相减得到 $\operatorname{Tr}(W^*W)=0$。因此 $W=0$，即 $H=E(H)\in\mathcal B$。

</div>

<div data-mb-solution="ch04-ex04-answer" data-mb-for="ch04-ex04">

**练习 4.4 解。** 先设 $r\ge 2$。从第 $j$ 个坐标块选取单位向量 $u_j$，令 $u=\sum_j u_j$，取 $X=uu^*\ge 0$。因为 $P_j u=u_j$，定义 4.1 给出 $E(X)=\sum_j u_ju_j^*$。这些 $u_j$ 两两正交。代入 $T_t(X)=(1-t)E(X)+tX$，分别用 $u$ 和 $v=u_1-u_2$ 检验二次型：
$$
u^*T_t(X)u=r(1+(r-1)t),
\qquad
v^*T_t(X)v=2(1-t).
$$
第一式用了 $u^*u=r$，第二式用了 $u^*v=0$。若 $T_t$ 为正，两式都非负，故必须有 $-1/(r-1)\le t\le 1$。

为证充分性，先看两个端点。$T_1$ 是恒等映射，每一阶扩张也都是恒等映射。另一个端点满足
$$
T_{-1/(r-1)}(X)
=\frac{rE(X)-X}{r-1}
=\frac1{r-1}\sum_{i<j}(P_i-P_j)X(P_i-P_j).
$$
最后一个等号可逐项展开：每个 $P_iXP_i$ 出现 $r-1$ 次，每个 $P_iXP_j$（$i\ne j$）出现一次并带负号，而 $\sum_{i,j}P_iXP_j=X$。按命题 4.7 的块计算，每一阶扩张都把上式中的 $P_i-P_j$ 换成 $I_k\otimes(P_i-P_j)$。这些夹乘项把半正定矩阵送到半正定矩阵，所以该端点也完全正。

$T_t$ 随 $t$ 仿射变化，区间内的每个 $T_t$ 都是两个端点映射的凸组合。每一阶扩张保留这个凸组合，因而仍为正。所求范围恰为 $[-1/(r-1),1]$。若 $r=1$，$E$ 就是恒等映射，$T_t$ 对所有实数 $t$ 都是恒等映射，因而都完全正。

</div>

<div data-mb-solution="ch04-ex05-answer" data-mb-for="ch04-ex05">

**练习 4.5 解。** 将 $[a_{ab}I_q]$ 写作 $A\otimes I_q$，其中 $A=[a_{ab}]$。块乘法给出 $(A\otimes I_q)(B\otimes I_q)=AB\otimes I_q$，取伴随给出 $(A\otimes I_q)^*=A^*\otimes I_q$。因此 $\mathcal A$ 是含 $I_{pq}$ 的星子代数。$F$ 复线性，取值于 $\mathcal A$；由于 $\operatorname{Tr}(a_{ab}I_q)=q a_{ab}$，$F$ 逐点固定 $\mathcal A$。再对对角块取迹并求和，得到
$$
\operatorname{Tr}(F(X))
=\sum_{a=1}^p\operatorname{Tr}(X_{aa})
=\operatorname{Tr}(X).
$$

记 $e_{ij}$ 为 $q$ 阶矩阵单位。令 $K_{ij}=q^{-1/2}(I_p\otimes e_{ij})$，其中 $I_p\otimes e_{ij}$ 是以 $p$ 个 $e_{ij}$ 为对角块的矩阵。对每个块，有
$$
\sum_{i,j=1}^q e_{ji}X_{ab}e_{ij}
=\sum_{i,j=1}^q (X_{ab})_{ii}e_{jj}
=\operatorname{Tr}(X_{ab})I_q.
$$
故 $F(X)=\sum_{i,j}K_{ij}^*XK_{ij}$。对任意 $k\ge 1$，按回顾 4.5 逐块作用，得到
$$
F^{(k)}(Z)=\sum_{i,j}(I_k\otimes K_{ij})^*Z(I_k\otimes K_{ij}).
$$
当 $Z\ge 0$ 时，每项都自伴，且在向量 $w$ 上的二次型等于 $Z$ 在 $(I_k\otimes K_{ij})w$ 上的二次型，因而非负。故 $F$ 完全正。

最后，$\mathcal A$ 中每个矩阵的块都是 $I_q$ 的标量倍数，因此每个这样的矩阵都与 $K_{ij}$ 和 $K_{ij}^*$ 交换。于是对所有 $B,C\in\mathcal A$，
$$
F(BXC)=\sum_{i,j} K_{ij}^*BXC K_{ij}
=B\left(\sum_{i,j}K_{ij}^*XK_{ij}\right)C
=BF(X)C.
$$
这补齐了定义 4.6 的双模性条件，所以 $F$ 是到 $\mathcal A$ 的保迹条件期望。

</div>


## 第五章

<div data-mb-solution="ch05-ex01-answer" data-mb-for="ch05-ex01">

**练习 5.1 解答。** $I+M_x$ 是乘以 $1+x$ 的算子，而 $1/(1+x)$ 在 $[0,1]$ 上有界，乘以这个函数就给出有界双侧逆。若逆为 $p(M_x)$，与 $I+M_x$ 相乘后得到恒等算子，因此 $(1+x)p(x)=1$ 几乎处处。等式两端连续，故在整个区间上相等；多项式 $(1+t)p(t)-1$ 在无穷多点为零，必恒为零。但在 $t=-1$ 处，它等于 $-1$，矛盾。

令 $p_N(x)=\tfrac12\sum_{k=0}^N((1-x)/2)^k$。因 $|(1-x)/2|\le1/2$，有限几何和的余项满足
$$
\sup_{x\in[0,1]}\left|p_N(x)-\frac1{1+x}\right|\le 2^{-(N+1)}.
$$
相应乘子差的算子范数不超过这个上界，故 $p_N(M_x)$ 依算子范数趋于环境逆，而逆不在 $\mathcal P$ 中。所以 $\mathcal P$ 不闭。这正是定理 5.3 的范数闭假设不能随意丢去的反例。

</div>

<div data-mb-solution="ch05-ex02-answer" data-mb-for="ch05-ex02">

**练习 5.2 解答。** 在 $\mathcal C$ 的可逆性定义里，单位是 $P$；$\lambda P-zP=(\lambda-z)P$ 当且仅当 $z\ne\lambda$ 时有双侧逆 $(\lambda-z)^{-1}P$。所以谱为 $\{\lambda\}$。在 $M_2(\mathbb C)$ 中，$\lambda P-zI$ 的对角元为 $\lambda-z,-z$，它们都非零时才可逆，故谱为 $\{0,\lambda\}$。$\mathcal C$ 不含环境单位 $I$，所以不是定理 5.3 所要求的含同一个单位的子代数。具体说，另一个坐标上的零谱点来自环境空间多看的那一段作用。

</div>

<div data-mb-solution="ch05-ex03-answer" data-mb-for="ch05-ex03">

**练习 5.3 解答。** 对任何 $x\ne0$，至少有一个坐标非零，因此 $\langle x,Sx\rangle=\sum_{n\ge1}|x_n|^2/n>0$。然而 $\langle e_n,Se_n\rangle=1/n\to0$，所以不存在正的统一下界。和例题 5.7 一样逐对角项核对可逆性，$\sigma(S)=\{1/n:n\ge1\}\cup\{0\}$；$0$ 不是特征值，但 $Se_n\to0$，不能有有界逆。

$S^{1/2}=\operatorname{diag}(1/\sqrt n)$，这是正算子且平方为 $S$，由推论 5.5 知它是唯一的。只保留各算子前 $N$ 个对角元，得到有限秩算子，截断误差的算子范数分别为 $1/(N+1)$ 和 $1/\sqrt{N+1}$，都趋于零。因有限秩算子紧，而且紧算子的算子范数极限仍紧，所以二者都是紧算子。对平方根同样有 $S^{1/2}e_n\to0$，故也没有有界逆。逐向量严格为正，和存在统一正下界，是两个不同的条件。

</div>

<div data-mb-solution="ch05-ex04-answer" data-mb-for="ch05-ex04">

**练习 5.4 解答。** 若 $PQ=QP$，则 $Q$ 与 $P$ 的任意多项式交换，所以也与由多项式作范数极限得到的 $P^{1/2}$ 交换。因此 $PQ=P^{1/2}QP^{1/2}$ 是正算子，因为其二次型为 $\langle P^{1/2}x,Q P^{1/2}x\rangle$。若不交换，结论可以失败：取
$$
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
Q=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}.
$$
两者是正交投影，而 $PQ=\frac12\begin{pmatrix}1&1\\0&0\end{pmatrix}$ 不自伴，当然不正。

若 $\|h\|\le c$，由 Cauchy–Schwarz 有 $|\langle x,hx\rangle|\le c\|x\|^2$，即 $-cI\le h\le cI$。反过来，$cI+h$ 与 $cI-h$ 正且交换，所以 $c^2I-h^2\ge0$。于是 $\|hx\|^2=\langle x,h^2x\rangle\le c^2\|x\|^2$，得到 $\|h\|\le c$；这也涵盖 $c=0$ 的情形。

</div>

<div data-mb-solution="ch05-ex05-answer" data-mb-for="ch05-ex05">

**练习 5.5 解答。** 若 $h$ 自伴，映射保持单位并保持乘法，因此把 $h-\lambda I$ 的任何双侧逆送到 $\rho(h)-\lambda I$ 的双侧逆。故 $\sigma_{\mathcal B}(\rho(h))\subseteq \sigma_{\mathcal A}(h)$。令 $K=\sigma_{\mathcal A}(h)$。对 $f\in C(K)$，由命题 5.6，$\rho$ 与算子范数极限交换；用同一多项式列同时逼近 $f$ 和它在 $\sigma_{\mathcal B}(\rho(h))$ 上的限制，得到
$$
\rho(f(h))=\big(f|_{\sigma_{\mathcal B}(\rho(h))}\big)(\rho(h)).
$$
若 $\|\rho(h)\|=m<\|h\|$，取 $f(t)=\max\{|t|-m,0\}$ 在 $K$ 上的限制。它在 $\sigma_{\mathcal B}(\rho(h))$ 上恒为零；另一方面，$\|h\|=\max_{t\in K}|t|$，故 $f$ 在 $K$ 上不恒为零。等距的连续演算给出 $f(h)\ne0$，而上式给出 $\rho(f(h))=0$，与单射性矛盾。因此自伴元范数保持。

对任意 $a$，将此结论用于 $a^*a$，由 $C^*$ 恒等式，
$$
\|\rho(a)\|^2=\|\rho(a^*a)\|=\|a^*a\|=\|a\|^2.
$$
所以 $\rho$ 等距。若 $\rho(a_n)$ 在 $\mathcal B$ 中收敛，则 $(a_n)$ 是 Cauchy 列，因 $\mathcal A$ 完备，收敛到某个 $a\in\mathcal A$；连续性给出原极限为 $\rho(a)$，故像闭。

</div>

## 第六章

<div data-mb-solution="ch06-ex01-answer" data-mb-for="ch06-ex01">

**练习 6.1 解答。** 令 $J=\{j:p_j>0\}$。$\varphi(a^*a)=\sum_{j\in J}p_j|a_j|^2$，故 $N_\varphi=\{a:a_j=0\text{ 对 }j\in J\}$。商空间可识别为 $\mathbb C^J$，使用内积 $\langle x,y\rangle=\sum_{j\in J}p_j\overline{x_j}y_j$，已完备。$\pi_\varphi(a)$ 在其中逐坐标乘以 $a_j$，而 $\xi_\varphi$ 是全 $1$ 向量，范数为一；让 $a$ 变化即可产生各个 $J$ 坐标，所以它循环。

表示忠实恰当 $J$ 包含所有坐标。若 $J$ 只含一点，空间一维且表示不可约，故态纯；若 $J$ 至少含两点，每个单坐标方向都是非零真闭不变子空间，故态不纯。等价地，纯性恰当某个 $p_j=1$，其他全为零。

</div>

<div data-mb-solution="ch06-ex02-answer" data-mb-for="ch06-ex02">

**练习 6.2 解答。** 由于
$$
\varphi(a^*a)=\tfrac12\|a e_1\|^2+\tfrac12\|a e_2\|^2,
$$
$N_\varphi$ 恰由前两列为零的矩阵组成。矩阵单位 $E_{13}$ 属于 $N_\varphi$，但乘在右边的 $E_{31}$ 给出 $E_{13}E_{31}=E_{11}\notin N_\varphi$，所以它不是右理想。由例题 6.4，此处 $n=3,r=2$，空间维数为 $6$。态不忠实，因为 $E_{33}\ne0$ 且 $\varphi(E_{33}^*E_{33})=0$。表示是忠实的：左乘算子若把所有前两列任取、第三列为零的矩阵都送到零，它就必须把任意第一列向量送到零，所以左乘的矩阵为零。

</div>

<div data-mb-solution="ch06-ex03-answer" data-mb-for="ch06-ex03">

**练习 6.3 解答。** 积分给出正泛函，且 $\varphi(1)=1$。$\varphi(|f|^2)=0$ 恰当 $f$ 在 $[0,1/2]$ 上恒为零：若连续函数在该区间某点非零，则在区间内一个正测度的邻域内保持绝对值为正。于是 $[f]\mapsto f|_{[0,1/2]}$ 把商空间等距嵌入 $L^2([0,1/2],2\,dx)$。任一该子区间上的连续函数都可在右半区间外延成常值，所以限制像包含所有连续函数；连续函数在这个 $L^2$ 空间稠密（例如用连续分段线性函数逼近区间的示性函数，再逼近简单函数）。于是完备化就是该 $L^2$ 空间。

$\pi_\varphi(f)$ 在这个空间上乘以 $f|_{[0,1/2]}$，循环向量为常数 $1$。乘子为零当且仅当 $f|_{[0,1/2]}=0$：正向将算子用在常数 $1$，得到此限制在 $L^2$ 中为零，再用连续性。因而 $\ker\pi_\varphi=\{f:f|_{[0,1/2]}=0\}$。例如 $f(x)=\max\{x-1/2,0\}$ 是原代数非零的连续函数，在这个表示中却为零；态没有对右半区间的取值赋予任何权重。

</div>

<div data-mb-solution="ch06-ex04-answer" data-mb-for="ch06-ex04">

**练习 6.4 解答。** 记 $\pi=\pi_1\oplus\pi_2$，$\eta=\sqrt t\,\xi_1\oplus\sqrt{1-t}\,\xi_2$。则 $\|\eta\|=1$，且直和的内积公式给出 $\langle\eta,\pi(a)\eta\rangle=t\varphi_1(a)+(1-t)\varphi_2(a)$。记 $K=\overline{\{\pi(a)\eta:a\in\mathcal A\}}$。因为 $\pi(b)\pi(a)\eta=\pi(ba)\eta$，$K$ 对每个 $\pi(b)$ 不变，对其伴随也不变。在 $K$ 上限制表示，$\eta$ 为循环向量且实现 $\varphi$，故定理 6.3 的唯一性给出所求的酉等价。

若两三元组相同，写为 $(\pi_0,H_0,\xi_0)$，则
$$
K=\{\sqrt t\,x\oplus\sqrt{1-t}\,x:x\in H_0\}.
$$
这是因为 $x=\pi_0(a)\xi_0$ 跑过 $H_0$ 的一个稠密子空间，而所写映射是等距的，故其全像为闭集。对任意 $x\ne0$，向量 $\sqrt{1-t}\,x\oplus(-\sqrt t\,x)$ 非零且垂直于 $K$，所以 $K$ 不是整个直和。即使混合公式确实给出正确的向量读数，也还必须检查那个向量是否循环。

</div>

<div data-mb-solution="ch06-ex05-answer" data-mb-for="ch06-ex05">

**练习 6.5 解答。** 按各列把 $M_{n,r}(\mathbb C)$ 看作 $r$ 个 $\mathbb C^n$ 的直和。在这组坐标中，左乘 $a$ 在各列施加同一个 $a$。若算子 $T$ 与所有这种左乘交换，则它的每个列到列的块 $T_{ij}\in M_n(\mathbb C)$ 都与一切 $a\in M_n(\mathbb C)$ 交换。与各对角矩阵单位交换迫使 $T_{ij}$ 为对角矩阵，与各 $E_{kl}$ 交换进一步迫使其对角元相等；$n=1$ 时结论直接成立。故 $T_{ij}=q_{ij}I_n$。于是输出的第 $i$ 列为 $\sum_j q_{ij} X_j$（$X_j$ 是输入第 $j$ 列），这正是右乘矩阵 $B$ 的第 $i$ 列，其中 $B_{ji}=q_{ij}$。反过来，左乘与右乘由结合律总是交换，所以得到全部交换子。

若 $r=1$，交换子只含标量；若 $r>1$，右乘一个非平凡的坐标投影就给出非标量元素。因此由定理 6.6，态纯恰当 $r=1$，与第二章的秩判据一致。

</div>


## 第七章

<div data-mb-solution="ch07-ex01-answer" data-mb-for="ch07-ex01">

**练习 7.1 解。** 按第二章，态为 $\varphi(b)=\operatorname{Tr}(Rb)$，其中 $R$ 是迹为 $1$ 的正矩阵。$\varphi(E_{12})=R_{21}$；由正性，$|R_{21}|^2\le R_{11}R_{22}$。而两个对角项非负、和为 $1$，乘积至多是 $1/4$。取
$$
R=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}
$$
可取到 $|\varphi(E_{12})|=1/2$，所以这就是最大值。

另一方面，$a^*a=E_{22}$，取 $R=E_{22}$ 即使 $\varphi(a^*a)=1$，且任何态对 $0\le E_{22}\le I$ 的读数都不超过 $1$。$E_{12}$ 把第二个标准基向量送到第一个，并把它的正交补送为零，所以 $\|a\|=1$。因此 $a$ 的态读数绝对值至多 $1/2$，而 $a^*a$ 的最大读数确实等于 $\|a\|^2$，两者不能互换。

</div>

<div data-mb-solution="ch07-ex02-answer" data-mb-for="ch07-ex02">

**练习 7.2 解。** 对角矩阵的态读数只由密度矩阵的对角项决定，所以延拓的全部密度矩阵必形如
$$
R_z=\begin{pmatrix}t&z\\\overline z&1-t\end{pmatrix},
\qquad |z|^2\le t(1-t).
$$
反过来，在这个范围内对角项非负、行列式非负，故 $R_z$ 为正；它的迹为 $1$，确实给一个态。若 $t=0$ 或 $1$，条件迫使 $z=0$，延拓唯一；若 $0<t<1$，不等式允许一个正半径的圆盘，故不唯一。第二章或第六章已给出矩阵态纯当且仅当密度矩阵秩一。此处因迹为 $1$，秩一恰是行列式为零，所以纯延拓为 $|z|^2=t(1-t)$ 的那些；两个端点各自唯一的延拓也纯。

</div>

<div data-mb-solution="ch07-ex03-answer" data-mb-for="ch07-ex03">

**练习 7.3 解。** 对单位向量 $u\in L^2([0,1])$，读数为 $\int_0^1 x|u(x)|^2\,dx\le1$。若等于 $1$，则 $\int_0^1(1-x)|u(x)|^2\,dx=0$，从而 $u$ 在几乎处处的 $x<1$ 为零。点 $1$ 的测度为零，得到 $\|u\|=0$，矛盾。取 $u_n=\sqrt n\,\mathbf 1_{[1-1/n,1]}$，它的范数是 $1$，读数为
$$
n\int_{1-1/n}^{1} x\,dx=1-\frac{1}{2n}.
$$
故上确界仍是 $1$。$f\mapsto f(1)$ 是一个态，直接在 $h$ 上读出 $1$，所以它不是这一个具体乘子表示里的单位向量态。

这个态的 GNS 零空间是 $\{f:f(1)=0\}$，商由 $[f]\mapsto f(1)$ 等距同构到 $\mathbb C$；完备化不增加向量。循环向量对应 $1$，$f$ 的表示是数乘 $f(1)$。

</div>

<div data-mb-solution="ch07-ex04-answer" data-mb-for="ch07-ex04">

**练习 7.4 解。** 若 $\varphi$ 是态，记 $p_i=\varphi(e_i)\ge0$。任取有限集 $F\subseteq I_0$，因为 $\sum_{i\in F}e_i\le I$，所以 $\sum_{i\in F}p_i\le1$。因此对每个正整数 $m$，满足 $p_i\ge1/m$ 的指标至多 $m$ 个；否则取 $m+1$ 个已经超出 $1$。$p_i>0$ 的全部指标都落在这些有限集的可数并中，故至多可数。$I_0$ 不可数，必有某个 $e_i\ne0$ 却 $\varphi(e_i^*e_i)=p_i=0$，不忠实。论证只用有限个投影相加的估计，不假定态对不可数和可加。

</div>

<div data-mb-solution="ch07-ex05-answer" data-mb-for="ch07-ex05">

**练习 7.5 解。** 定义 $\varphi(f)=\sum_{j\ge1}2^{-j} f(x_j)$，级数按 $\|f\|_\infty$ 控制而绝对收敛。各点求值都是态，故其加权和也为态。若 $f\ne0$，有一处 $|f|>0$，由连续性存在一个 $|f|>0$ 的开邻域，其中必有某个 $x_j$。于是 $\varphi(f^*f)\ge2^{-j}|f(x_j)|^2>0$，故忠实。单点求值只读一个点：若 $K$ 有另一个点，连续函数 $x\mapsto d(x,x_j)$ 非零却在 $x_j$ 为零，所以不忠实；若 $K$ 只有一个点，则其唯一点态忠实。

对任意 $x\in K$，点求值态的 GNS 空间为一份 $\mathbb C$，表示为乘 $f(x)$。直和是 $\ell^2(K)$，$f$ 在每一坐标上乘 $f(x)$，所以表示的范数是 $\sup_{x\in K}|f(x)|$：上界逐坐标平方求和，下界在单个坐标向量上测量。只用这些态已足以等距。

</div>

## 第八章

<div data-mb-solution="ch08-ex01-answer" data-mb-for="ch08-ex01">

**练习 8.1 解。** 反向移位的幂删掉前 $n$ 项后向前平移，故对任一 $x=(x_j)$，
$$
\|(S^*)^n x\|^2=\sum_{j>n}|x_j|^2\to0.
$$
因此 $S^{*n}$ 强收敛到 $0$。对任意 $x,y$，$\langle y,S^n x\rangle=\langle (S^*)^n y,x\rangle\to0$，故 $S^n$ 弱收敛到 $0$；但 $\|S^n e_1\|=1$，所以不强收敛。对强收敛序列 $S^{*n}\to0$ 取伴随得到的序列不强收敛，说明取伴随不对 SOT 连续。两个序列都弱收敛到零，而 $S^{*n}S^n=I$ 恒成立，所以 WOT 下两个同时变动的因子的乘积不一定收敛到限值乘积。这不反驳固定一个因子时的连续性。

</div>

<div data-mb-solution="ch08-ex02-answer" data-mb-for="ch08-ex02">

**练习 8.2 解。** 将任意算子写成 $n\times n$ 个 $m$ 阶矩阵的块。与 $E_{ii}\otimes I_m$ 交换，意味着第 $i$ 个坐标块和其补空间都不变，所以所有非对角块必须为零。若与每个 $E_{ij}\otimes I_m$ 也交换，则从第 $j$ 块到第 $i$ 块的恒等拷贝在两个顺序下都要给相同值，迫使第 $i$、第 $j$ 对角块相同。因此 $\mathcal A'$ 只含 $I_n\otimes b$，而这样的算子显然与每个 $a\otimes I_m$ 交换，故交换子就是 $I_n\otimes M_m(\mathbb C)$。交换两个张量因素，再用同一块论证，得到它的交换子为 $M_n(\mathbb C)\otimes I_m$，亦即 $\mathcal A''=\mathcal A$。

</div>

<div data-mb-solution="ch08-ex03-answer" data-mb-for="ch08-ex03">

**练习 8.3 解。** 与 $\mathcal A$ 交换恰意味着与 $P$ 交换，因而须分别保持 $H_1,H_2$，所以 $\mathcal A'=\mathcal B(H_1)\oplus\mathcal B(H_2)$，作为块对角代数包含于 $\mathcal B(H)$。它还含有 $P$，故在其交换子里也只能有块对角算子；每块都要与该块上的全部有界算子交换。特别是与每个秩一投影交换，故保持每条直线，比较线性无关向量及其和便知是标量（若块只有一维则直接成立）。所以
$$
\mathcal A''=\{\lambda_1P+\lambda_2(I-P):\lambda_1,\lambda_2\in\mathbb C\}.
$$
$\mathcal A$ 本身强闭：若 $\lambda_\eta P$ 强收敛到 $T$，对 $H_1$ 中固定单位向量 $u$ 取 $\langle u,\lambda_\eta Pu\rangle=\lambda_\eta$，得这些标量趋于某个 $\lambda$。于是对任意向量，$\lambda_\eta P$ 作用的极限就是 $\lambda P$，故 $T=\lambda P$。$\mathcal A$ 与 $\mathcal A''$ 不同，因为 $I-P\ne0$ 不在前者中。这里 $\mathcal A$ 没有包含环境单位 $I$；它虽有自己的乘法单位 $P$，仍不能满足定理中的条件。

</div>

<div data-mb-solution="ch08-ex04-answer" data-mb-for="ch08-ex04">

**练习 8.4 解。** 标准基 $(e_j)$ 弱收敛到 $0$，因为任意 $\ell^2$ 向量的第 $j$ 项趋于零。若 $K$ 紧而 $\|Ke_j\|$ 不趋于零，可选一个范数下界为正的子序列；紧性给它一个范数收敛的子子序列，然而 $K$ 保持弱收敛，所以该极限一定是零，矛盾。因而 $\|Ke_j\|\to0$。对任意 $\lambda\in\mathbb C$ 和紧算子 $K$，
$$
\|(S-\lambda I-K)e_j\|
\ge\|e_{j+1}-\lambda e_j\|-\|Ke_j\|
=\sqrt{1+|\lambda|^2}-\|Ke_j\|.
$$
取极限下界，得 $\|S-\lambda I-K\|\ge1$；取 $\lambda=0,K=0$ 即等于 $1$，故距离恰为 $1$。

令 $P_N$ 为投影到前 $N$ 条标准基的线性张成，$SP_N$ 为有限秩。任给向量 $x$，由 $S$ 等距，
$$
\|(S-SP_N)x\|=\|(I-P_N)x\|\to0.
$$
所以它们强逼近 $S$，但上面的距离表明不可能靠 $\mathcal A$ 在范数上逼近到误差小于 $1$。

</div>

<div data-mb-solution="ch08-ex05-answer" data-mb-for="ch08-ex05">

**练习 8.5 解。** 若 $x=0$，任取 $A=0$。若 $x\ne0$，先取正交归一基 $u=x/\|x\|,v$。在这组基下把 $A$ 的第一列设为 $Tu$ 的坐标，这就强制 $Au=Tu$；把第二列的第二项设为第一列第一项的相反数，第二列的第一项任取，便得 $\operatorname{Tr}(A)=0$。于是 $Ax=Tx$。

现在反设某个迹为零的 $A$ 同时使两个 $\|(I-A)e_j\|$ 小于 $1$。则
$$
2=|\operatorname{Tr}(I-A)|
=\left|\sum_{j=1}^2\langle e_j,(I-A)e_j\rangle\right|
\le\sum_{j=1}^2\|(I-A)e_j\|<2,
$$
矛盾。这里“对每条 $x$ 选一个 $A$”没有推出“对两条基向量选同一个 $A$”，正说明定理需要把有限向量族组成直和里的一条向量来约束共同近似元。这个线性空间并非含幺星子代数：$I$ 不在其中，且 $\operatorname{diag}(1,-1)$ 的平方是 $I$，所以它也不闭于相乘。

</div>

## 第九章

<div data-mb-solution="ch09-ex01-answer" data-mb-for="ch09-ex01">

**练习 9.1 题解。** $\mathcal B$ 由两个正交投影 $P,I-P$ 张成。前块的迹为 $1+5=6$，秩为 $2$，后块的迹为 $4$，秩为 $1$。所以由 (9.2)，$E_{\mathcal B}(A)=\operatorname{diag}(3,3,4)$。第四章的块对角压缩给 $\begin{pmatrix}1&2&0\\2&5&0\\0&0&4\end{pmatrix}$。两者都删除了跨块的 $3$；块对角压缩仍保留前块的 $2$ 和两个不同的对角元 $1,5$，而 $E_{\mathcal B}$ 只保留前块的平均值 $3$，因为 $\mathcal B$ 不能区分前块内的方向。

</div>

<div data-mb-solution="ch09-ex02-answer" data-mb-for="ch09-ex02">

**练习 9.2 题解。** 因 $E_{\mathcal B}(A)\in\mathcal B\subseteq\mathcal C$，$E_{\mathcal C}E_{\mathcal B}=E_{\mathcal B}$。取迹内积伴随，再得 $E_{\mathcal B}E_{\mathcal C}=E_{\mathcal B}$。以两个块的单位投影作为 (9.2) 的 $P_j$，对给出的矩阵，投到 $\mathcal B$ 得 $(4/2)I_2\oplus(3/3)I_3=2I_2\oplus I_3$。投到全体标量矩阵只保普通迹 $4+3=7$，故为 $(7/5)I_5$。这不是两个块均值的算术平均 $3/2$：两个块的大小不同，必须按秩加权。

</div>

<div data-mb-solution="ch09-ex03-answer" data-mb-for="ch09-ex03">

**练习 9.3 题解。** $F$ 的两列编号相差 $k$ 时，内积为 $n^{-1}\sum_{a=0}^{n-1}\omega^{ak}$；若相同为 $1$，否则为 $0$（几何级数），故 $F$ 酉。新基向量与每个标准基向量的内积模平方都为 $1/n$，所以例 9.3 适用：若 $\mathcal C=F\mathcal B F^*$，就有 $E_{\mathcal C}E_{\mathcal B}(A)=\tau_n(A)I$。这一复合是自伴投影，故反次序也相同。若 $A$ 属于交，复合应固定它，于是 $A=\tau_n(A)I$；反之任何标量矩阵在交里。因此交为 $\mathbb C I$，两个期待交换。

</div>

<div data-mb-solution="ch09-ex04-answer" data-mb-for="ch09-ex04">

**练习 9.4 题解。** $I,Z,H$ 都有迹二范数 $1$，$Z,H$ 的迹为零，且 $\tau_2(ZH)=\cos\theta$。记 $\gamma=\cos\theta$。于是
$$
E_{\mathcal B}E_{\mathcal C}(A)=\tau_2(A)I+\gamma\,\tau_2(HA)Z.
$$
复合再作用在 $Z$ 上，先由 $E_{\mathcal C}$ 送到 $\gamma H$，再送到 $\gamma^2 Z$，故
$$
(E_{\mathcal B}E_{\mathcal C})^m(A)=\tau_2(A)I+\gamma^{2m-1}\tau_2(HA)Z.
$$
对 $A=H$，正次序给 $\gamma Z$，反次序给 $\gamma^2 H$；因 $0<\gamma<1$ 且 $H,Z$ 不是同一条线，它们不同。每多交替一轮，非共同方向的系数乘 $\gamma^2$；共同方向为标量，一直不变。

</div>

<div data-mb-solution="ch09-ex05-answer" data-mb-for="ch09-ex05">

**练习 9.5 题解。** 若 $(PQ)^m=R$，左右各乘 $Q$，利用 $Q^2=Q$ 和 $QRQ=R$，得到 $S^m=(QPQ)^m=R$。$S$ 自伴且所有特征值在 $[0,1]$；其 $1$ 特征空间已知为 $\operatorname{ran}R$。其他特征值的 $m$ 次方必须为零，故也全为零，从而 $S=R$。对任意 $A$，
$$
\|PQA\|_2^2=\langle A,SA\rangle_2=\|RA\|_2^2.
$$
又 $RPQ=R$（因为 $RP=RQ=R$），所以 $PQA$ 在共同空间上的正交投影是 $RA$。两者范数相等，说明垂直分量为零，故 $PQA=RA$。对任意 $A$ 成立，所以 $PQ=R$。

</div>

## 第十章

<div data-mb-solution="ch10-ex01-answer" data-mb-for="ch10-ex01">

**练习 10.1 题解。** 取 $A=E_{12}$，$\Phi(A)=0$，而 $\Phi(A^*A)=\Phi(E_{22})=0$、$\Phi(AA^*)=\Phi(E_{11})=1$，所以只有第一条等式成立。压缩的等距像是 $\mathbb C e_1$，定理 10.2 要求 $A$ 与 $E_{11}$ 交换，即 $A$ 的两个非对角元都必须为零。反过来，任意对角矩阵都与 $E_{11}$ 交换，故完整乘法域正是对角代数。

</div>

<div data-mb-solution="ch10-ex02-answer" data-mb-for="ch10-ex02">

**练习 10.2 题解。** $X,Y$ 都是自伴酉矩阵，其相对酉矩阵 $YX=-i\operatorname{diag}(1,-1)$ 有两个不同特征值。按例 10.3，乘法域是其交换子，即所有对角矩阵。直接乘开也可见
$$
\Phi\begin{pmatrix}a&b\\c&d\end{pmatrix}
=\begin{pmatrix}d&0\\0&a\end{pmatrix}.
$$
于是它在乘法域上交换两个对角坐标，并非恒等。要被固定，矩阵必须对角且 $a=d$，所以固定代数是 $\mathbb C I$，严格小于乘法域。

</div>

<div data-mb-solution="ch10-ex03-answer" data-mb-for="ch10-ex03">

**练习 10.3 题解。** $p=0$ 时为恒等，乘法域为 $M_2$。设 $0<p<1$，记 $s=\sqrt{1-p}>0$。在本章记号中，这个对偶映射的 $L_1=\operatorname{diag}(1,s)$，$L_2=\sqrt p E_{12}$。若 $A=\begin{pmatrix}a&b\\c&d\end{pmatrix}$ 在乘法域中，两个等号推出 $A L_1=L_1\Phi_p^\vee(A)$，以及对 $A^*$ 的同一关系。第三章的公式给
$$
A L_1-L_1\Phi_p^\vee(A)=
\begin{pmatrix}0&0\\p c&s p(d-a)\end{pmatrix}.
$$
故 $c=0,d=a$，对 $A^*$ 再得 $b=0$。所以只可能是标量，且标量当然在域中。若 $p=1$，$\Phi_p^\vee(A)=aI$，两条标量平方缺陷分别是 $|c|^2,|b|^2$，均为零恰当 $A$ 对角。故三段答案为 $M_2,\mathbb C I$、对角代数。

</div>

<div data-mb-solution="ch10-ex04-answer" data-mb-for="ch10-ex04">

**练习 10.4 题解。** 若 $A$ 固定，第一条缺陷 $Z=\Phi(A^*A)-A^*A\ge0$，而 $\omega_H(Z)=0$ 由不变性得到。因为 $H\ge\lambda I$ 对某 $\lambda>0$ 成立，有
$$
\operatorname{Tr}(HZ)\ge\lambda\operatorname{Tr}(Z),
$$
差额是 $\operatorname{Tr}(Z^{1/2}(H-\lambda I)Z^{1/2})\ge0$。所以 $\operatorname{Tr}(Z)=0$，即 $Z=0$。对 $A^*$ 同样，故 $A$ 在乘法域。定理 10.4 剩下的等距坐标比较不再用迹，原样给固定代数为 Kraus 交换子。对 $\Phi_p^\vee$，有 $\Phi_p^\vee(E_{22})=(1-p)E_{22}$；若 $p>0$ 且 $\omega_H$ 不变，必有 $\omega_H(E_{22})=0$，而正定 $H$ 会给 $\omega_H(E_{22})=H_{22}>0$，矛盾。

</div>

<div data-mb-solution="ch10-ex05-answer" data-mb-for="ch10-ex05">

**练习 10.5 题解。** 对假设的等式取归一化迹。$E_{\mathcal B}$ 保迹，左边为 $\|A\|_2^2$，右边为 $\|E_{\mathcal B}(A)\|_2^2$。由正交投影的勾股公式，
$$
\|A\|_2^2-\|E_{\mathcal B}(A)\|_2^2=\|A-E_{\mathcal B}(A)\|_2^2.
$$
故等式迫使 $A=E_{\mathcal B}(A)\in\mathcal B$。反过来，$\mathcal B$ 对伴随和乘法封闭，且投影逐点固定它，所以其中的 $A$ 满足两条等式。由定理 10.2，乘法域正是 $\mathcal B$；因值域为 $\mathcal B$ 且 $E_{\mathcal B}$ 幂等，固定代数也正是它。

</div>

## 第十一章

<div data-mb-solution="ch11-ex01-answer" data-mb-for="ch11-ex01">

**练习 11.1 题解。** $\Phi(E_{ab})=\bar z_a z_b E_{ab}$，每个系数都在单位圆上。平均迭代在 $z_a=z_b$ 时保留该单位，在 $z_a\ne z_b$ 时由等比求和消去它。因此在按同一个特征值分组后，极限只保留各组的方块。若 $U$ 所有 $z_a$ 相同，$\Phi$ 本身为恒等，幂列当然收敛；若有一对不同，则相应单位的相邻迭代差范数恒为 $|\bar z_a z_b-1|$，所以整个幂列不可能收敛。

</div>

<div data-mb-solution="ch11-ex02-answer" data-mb-for="ch11-ex02">

**练习 11.2 题解。** 记录 $D$ 的两个对角符号相反：$D E_{aa}D=E_{aa}$，而 $D E_{ab}D=-E_{ab}$ 对 $a\ne b$。所以 $\Phi_p$ 在对角空间乘 $1$，在非对角空间乘 $1-2p$。$p=0$ 时外围代数为全 $M_2$ 且幂为恒等。$0<p<1$ 时只有对角空间是外围，幂极限为取对角的条件期望。$p=1$ 时非对角特征值为 $-1$，外围是全 $M_2$，但幂列在这部分交替变号，无极限；平均仍趋向取对角。

</div>

<div data-mb-solution="ch11-ex03-answer" data-mb-for="ch11-ex03">

**练习 11.3 题解。** 分解 $A=aI+A_0$，其中 $a=\operatorname{Tr}(A)/n$、$\operatorname{Tr}(A_0)=0$。两部分正交，且
$$
\Phi^N(A)=aI+q^N(U^*)^N A_0 U^N
$$
由范数不变的酉共轭的迭代直接得出。因为 $q<1$，固定部分恰是标量，极限把 $A$ 送到 $aI$。在迹为零的非零向量上，差作用后范数正好乘 $q^N$；在标量方向为零。故诱导范数为 $q^N$，也涵盖 $q=0$、$N\ge1$ 的情形。

</div>

<div data-mb-solution="ch11-ex04-answer" data-mb-for="ch11-ex04">

**练习 11.4 题解。** 用 $\|A\|_\rho^2=\operatorname{Tr}(\rho A^*A)$，因 $\rho>0$ 这是内积范数平方。Schwarz 不等式以及不变态给
$$
\|\Phi(A)\|_\rho^2\le\operatorname{Tr}(\rho\Phi(A^*A))
=\operatorname{Tr}(\rho A^*A).
$$
若 $\Phi(A)=\lambda A$、$|\lambda|=1$，则取等。令 $D_A=\Phi(A^*A)-\Phi(A)^*\Phi(A)\ge0$，有 $\operatorname{Tr}(\rho D_A)=0$。由于 $\rho\ge cI$ 对某个 $c>0$ 成立，$0\ge c\operatorname{Tr}(D_A)$，迫使 $D_A=0$。同理对 $A^*$，其特征值为 $\bar\lambda$，得到另一条等式。这里不能只知道 $\rho$ 半正定；若在某些方向权为零，就不能从加权迹零推回正缺陷为零。

</div>

<div data-mb-solution="ch11-ex05-answer" data-mb-for="ch11-ex05">

**练习 11.5 题解。** 在每个外围特征空间，$\Phi^{rk}$ 的标量是 $\lambda^{rk}=1$；正交补上按定理 11.2 趋零，所以极限为到 $\mathcal A_{\rm per}$ 的迹正交投影 $P_{\rm per}$。因 $\mathcal A_{\rm per}$ 是含幺星子代数，这也是保迹条件期望。对 $\lambda^r=1$，$r^{-1}\sum_{j=0}^{r-1}\lambda^j$ 只在 $\lambda=1$ 时为一，其他情况为零。故
$$
E_{\mathcal F}=\left(\frac1r\sum_{j=0}^{r-1}\Phi^j\right)P_{\rm per}.
$$

</div>

## 第十二章

<div data-mb-solution="ch12-ex01-answer" data-mb-for="ch12-ex01">

**练习 12.1 题解。** 令 $U_t=e^{itH}$。$U_t A U_t^*$ 对 $t$ 的导数是 $i[H,U_t A U_t^*]$，初值为 $A$，故 $e^{t\mathcal L}(A)=U_t A U_t^*$。因为 $H=H^*$，$U_t$ 酉，所以共轭保单位、保迹；它在任意矩阵放大上也是用 $I_k\otimes U_t$ 的酉共轭，故完全正。

</div>

<div data-mb-solution="ch12-ex02-answer" data-mb-for="ch12-ex02">

**练习 12.2 题解。** 写 $D=\operatorname{diag}(1,-1)$，$\mathcal L(A)=\gamma DAD-\gamma A$。令 $v=(I\otimes D)\Omega$，则
$$
C_{\mathcal L}=\gamma vv^*-\gamma\Omega\Omega^* .
$$
$\Omega^*v=\operatorname{Tr}D=0$，所以压缩后第二项消失、第一项不动。若 $\gamma=0$，压缩为零。若 $\gamma>0$，它秩为一，唯一非零特征值为 $\gamma\|v\|^2=2\gamma$。

</div>

<div data-mb-solution="ch12-ex03-answer" data-mb-for="ch12-ex03">

**练习 12.3 题解。** 因 $V^*V=\gamma E_{22}$，首项 $V^* E_{ab} V$ 仅在 $a=b=1$ 时非零，值为 $\gamma E_{22}$。两个负项由 $E_{22}$ 左、右乘，给
$$
\mathcal L(E_{11})=\gamma E_{22},\quad
\mathcal L(E_{22})=-\gamma E_{22},\quad
\mathcal L(E_{12})=-\tfrac\gamma2 E_{12},\quad
\mathcal L(E_{21})=-\tfrac\gamma2 E_{21}.
$$
所以 $I$ 固定、$E_{22}$ 随时间按 $e^{-\gamma t}$ 衰减；用 $E_{11}=I-E_{22}$ 得 $e^{t\mathcal L}(E_{11})=E_{11}+(1-e^{-\gamma t})E_{22}$。在 $t>0$ 时它的迹严格大于 $1$，故映射虽含幺，却不保普通迹。

</div>

<div data-mb-solution="ch12-ex04-answer" data-mb-for="ch12-ex04">

**练习 12.4 题解。** 任意表示中，把 $V_j^*AV_j$ 对应的 Choi 向量记为 $v_j=(I\otimes V_j^*)\Omega$。其他项可以合在 $KA+AK^*$，其 Choi 矩阵为 $v\Omega^*+\Omega v^*$，两侧压缩后消失。因此
$$
P_\perp C_{\mathcal L}P_\perp=\sum_j(P_\perp v_j)(P_\perp v_j)^* .
$$
每项秩至多一，故至少需这么多项。反过来，对正压缩块作谱分解，用恰好该秩个向量组成秩一和，然后依定理 12.1 构造 $V_j$ 并把其余项交给 $K$。这些向量都在 $\Omega^\perp$ 中，所以 $\operatorname{Tr}(V_j^*)=\Omega^*v_j=0$，也就是 $\operatorname{Tr}V_j=0$。零秩时允许空族。

</div>

<div data-mb-solution="ch12-ex05-answer" data-mb-for="ch12-ex05">

**练习 12.5 题解。** 交换子部分满足 Leibniz 规则，故在左边完全抵消。对单个 $V$，将三项展开，边缘的 $V^*V A^*A$ 与 $A^*A V^*V$ 恰好抵消，剩下
$$
V^*A^*AV - V^*A^*V A - A^*V^*A V + A^*V^*V A
=(VA-AV)^*(VA-AV).
$$
对各 $V_j$ 求和便确立公式。一个这样的平方和是零，当且仅当每项为零（求迹得到各 Hilbert–Schmidt 范数平方之和）；所以条件恰是每个 $V_j$ 都与 $A$ 交换。

</div>

## 第十三章

<div data-mb-solution="ch13-ex01-answer" data-mb-for="ch13-ex01">

**练习 13.1 题解。** 实谱上对所有 $s\in\mathbb R$ 有 $|s-z|\ge|\operatorname{Im}z|$，故各预解式的范数至多为 $|\operatorname{Im}z|^{-1}$。对固定 $x$，用预解恒等式得到
$$
\left\|[(b_\iota-zI)^{-1}-(b-zI)^{-1}]x\right\|
\le |\operatorname{Im}z|^{-1}
\left\|(b-b_\iota)(b-zI)^{-1}x\right\|\longrightarrow0 .
$$
最右一条向量始终固定，不需假设 $\sup_\iota\|b_\iota\|<\infty$。

</div>

<div data-mb-solution="ch13-ex02-answer" data-mb-for="ch13-ex02">

**练习 13.2 题解。** 令 $s=f(t)$。若 $s\ne0$，二次式 $st^2-2t+s=0$ 的两个根为 $(1\pm\sqrt{1-s^2})/s$。在 $[-1,1]$ 中取减号分支，有理化得到
$g(s)=s/(1+\sqrt{1-s^2})$。这个式子也给 $g(0)=0$ 和 $g(\pm1)=\pm1$。加号分支在 $s\to0$ 时像 $2/s$，既不能在零附近有界，也不落在所需的区间里。

</div>

<div data-mb-solution="ch13-ex03-answer" data-mb-for="ch13-ex03">

**练习 13.3 题解。** 对每个有限维 $E$ 选单位向量 $\eta_E\in E^\perp$，令 $b_E=(\dim E)P_{\mathbb C\eta_E}$。固定 $x$，所有包含 $\operatorname{span}\{x\}$ 的 $E$ 都使 $b_Ex=0$，故强收敛到零。另一方面，每个给定的 $E_0$ 都能扩充成任意大的有限维 $E$，而 $\|b_E\|=\dim E$，故没有有界的尾网。

</div>

<div data-mb-solution="ch13-ex04-answer" data-mb-for="ch13-ex04">

**练习 13.4 题解。** $X(x,y)=(Ty,T^*x)$，平方范数至多为 $\|T\|^2(\|x\|^2+\|y\|^2)$。反过来取 $(0,y)$，令 $\|y\|=1$ 并取上确界，得到 $\|X\|\ge\|T\|$。若 $a_\iota$ 是 $X_\iota$ 的右上块，则 $\|(a_\iota-T)y\|\le\|(X_\iota-X)(0,y)\|$；自伴性给左下块 $a_\iota^*$，所以 $\|(a_\iota^*-T^*)x\|\le\|(X_\iota-X)(x,0)\|$。

</div>

<div data-mb-solution="ch13-ex05-answer" data-mb-for="ch13-ex05">

**练习 13.5 题解。** 选单位球中的稠密序列 $(x_j)$。对 $2T-I$ 取自伴缩量 $b_n\in\mathcal A$，使在 $x_1,\ldots,x_n$ 上的误差不超过 $1/n$，再令 $a_n=(b_n+I)/2$。每个 $a_n$ 是正缩量，且在稠密序列上强趋于 $T$；$\|a_n-T\|\le2$ 保证将稠密向量换成任意向量时只增加至多两倍的逼近误差。正缩量可有非 $\{0,1\}$ 的谱，这并不违反题意；例如 $T=I/2$ 甚至不可能是投影网的强极限，因为 $P_\iota^2-T^2=P_\iota(P_\iota-T)+(P_\iota-T)T$ 强趋于零。若 $P_\iota^2=P_\iota$，则强极限必满足 $T^2=T$。

</div>

## 第十四章

<div data-mb-solution="ch14-ex01-answer" data-mb-for="ch14-ex01">

**练习 14.1 题解。** 由定义 $R_{x,y}^*=R_{y,x}$，故 $R_{x,y}^*R_{x,y}=\|x\|^2R_{y,y}$。若 $x,y$ 均非零，它只有一个非零特征值 $\|x\|^2\|y\|^2$，若任一为零则全零，取平方根即得迹范数。$TR_{x,y}=R_{Tx,y}$；将其矩阵的对角项按正交基相加，得 $\sum_j\langle e_j,Tx\rangle\langle y,e_j\rangle=\langle y,Tx\rangle$。

</div>

<div data-mb-solution="ch14-ex02-answer" data-mb-for="ch14-ex02">

**练习 14.2 题解。** 对迹类 $s$，记 $d_j=\operatorname{Tr}(P_j s)$。任意有限指标集 $F$ 上，取对角缩量 $t$ 在 $j\in F$ 的值为 $\overline{d_j}/|d_j|$（$d_j=0$ 取零），在其他坐标取零，便有 $\sum_{j\in F}|d_j|=|\operatorname{Tr}(ts)|\le\|s\|_1$。故 $d\in\ell^1$。对任意有界对角 $T=\operatorname{diag}(t_j)$，前 $N$ 项的截断一致有界而强趋于 $T$，所以 $\operatorname{Tr}(Ts)=\sum_j t_jd_j$。因此被商掉的恰是全零对角的 $s$。给任意 $d\in\ell^1$，$\operatorname{diag}(d_j)$ 是迹范数 $\sum_j|d_j|$ 的代表，而上面的估计对所有代表成立，所以商范数恰等于 $\|d\|_{\ell^1}$。

</div>

<div data-mb-solution="ch14-ex03-answer" data-mb-for="ch14-ex03">

**练习 14.3 题解。** 任意 $x,y$ 有 $\langle y,T_nx\rangle=\langle y,e_n\rangle\langle e_1,x\rangle\to0$，因为 $\ell^2$ 列的坐标趋于零。$\|T_n\|=1$，故有界集合上的一致性给超弱收敛。但 $T_ne_1=e_n$ 总有范数一，否定了强收敛。

</div>

<div data-mb-solution="ch14-ex04-answer" data-mb-for="ch14-ex04">

**练习 14.4 题解。** 前 $N$ 个坐标的投影 $Q_N=\sum_{j=1}^N P_j$ 递增到 $I$：对任意向量，平方范数的尾和趋于零。有限可加性只给每个 $N$ 的 $\omega(Q_N)=0$，不约束极限读数。如果 $\omega$ 正规，则需 $\omega(I)=\lim_N\omega(Q_N)=0$，与态在 $I$ 上取值一冲突。区别只在过递增极限的环节。

</div>

<div data-mb-solution="ch14-ex05-answer" data-mb-for="ch14-ex05">

**练习 14.5 题解。** 用有限维子空间 $E$ 按包含关系作指标，选单位 $\eta_E\in E^\perp$，记 $P_E$ 为到 $\mathbb C\eta_E$ 的投影。$w_E=\operatorname{Tr}(P_Es)=\sum_j 2^{-j}|\langle e_j,\eta_E\rangle|^2>0$。令 $A_E=P_E/w_E$，则 $\operatorname{Tr}(A_Es)=1$。对任意 $x$，在所有含 $x$ 的 $E$ 上，$A_Ex=0$，故这是强收敛到零的网，当然也弱算子收敛；但指定的迹类读数没有趋于零。每条尾网都不能有统一范数界，否则 14.2 节会给出相反结论。

</div>

## 第十五章

<div data-mb-solution="ch15-ex01-answer" data-mb-for="ch15-ex01">

**解。** 由于 $e_{11}$ 的归一化迹为 $1/2$、$e_{10}$ 的为零，(15.3) 给
$$
E_1(e_{01}\otimes e_{11}+e_{11}\otimes e_{10}+e_{00}\otimes I_2)
=\tfrac12e_{01}+e_{00}.
$$
交换因子后变为
$$
E_1(e_{11}\otimes e_{01}+e_{10}\otimes e_{11}+I_2\otimes e_{00})
=\tfrac12e_{10}+\tfrac12I_2 .
$$
两个原矩阵的归一化全迹都是 $1/2$，两个期望的值却不同。这是因为期望留下第一因子上的矩阵，而非只留一个标量。

</div>

<div data-mb-solution="ch15-ex02-answer" data-mb-for="ch15-ex02">

**解。** 记 $d=2^n$。若 $a=0$，等式显然。取单位向量 $\xi$ 使 $\|a\xi\|=\|a\|$，另取单位向量 $\eta$。用 $b=\xi\eta^*$，其归一化平方范数为 $1/\sqrt d$，而 $ab=(a\xi)\eta^*$ 的平方范数为 $\|a\|/\sqrt d$。因此 $\|L_a\|\ge\|a\|$。右乘时取单位向量 $\xi'$ 使 $\|a^*\xi'\|=\|a^*\|$，以 $b'=\eta(\xi')^*$ 代入。$b'a=\eta(a^*\xi')^*$，由同样的范数比值得 $\|R_a\|\ge\|a^*\|=\|a\|$。两项的反向上界来自第十五章第一节的迹估计，故等号均成立。

</div>

<div data-mb-solution="ch15-ex03-answer" data-mb-for="ch15-ex03">

**解。** 由 (15.1) 逐次应用，有 $(E_mE_n(x))\Omega=P_mP_n x\Omega$。子空间递增，故两个投影乘积等于较小者；由于 $\Omega$ 分离，得到 $E_mE_n=E_{\min(m,n)}$。又 $E_n(x)\Omega=P_nx\Omega$ 在 $H_n$，$(x-E_n(x))\Omega=(I-P_n)x\Omega$ 与 $H_n$ 正交，因此
$$
\|x\Omega\|_2^2=\|E_n(x)\Omega\|_2^2+\|(x-E_n(x))\Omega\|_2^2.
$$
两个范数相等当且仅当第二项为零，而这由分离性恰等价于 $x=E_n(x)$，即 $x\in A_n$。

</div>

<div data-mb-solution="ch15-ex04-answer" data-mb-for="ch15-ex04">

**解。** 若 $\rho$ 是正规迹态，其在 $A_n$ 上的限制也是迹态。对 $i\ne j$，$e_{ii}e_{ij}=e_{ij}$、$e_{ij}e_{ii}=0$，由循环性得 $\rho(e_{ij})=0$。而 $e_{ij}e_{ji}=e_{ii}$、$e_{ji}e_{ij}=e_{jj}$，得所有对角值都相同；单位值为一，所以每个对角值为 $2^{-n}$。故 $\rho$ 在每层都与 $\tau$ 一致。

对任意 $x\in\mathcal R$，$E_n(x)$ 强收敛到 $x$，并被 $\|x\|$ 一致控制。第十四章给出有界集合上的超弱收敛，于是所有正规泛函的读数都可传到极限，而不仅是单个固定的矩阵元。故 $\rho(x)=\lim_n\rho(E_n(x))=\lim_n\tau(E_n(x))=\tau(x)$，得到在正规迹态中的唯一性。

</div>

<div data-mb-solution="ch15-ex05-answer" data-mb-for="ch15-ex05">

**解。** $b_j$ 在未被保留的因子上的迹为零，所以 (15.3) 给 $E_n(b_j)=0$ 当 $j>n$，在 $j\le n$ 时保持它不变。由于 $E_n$ 范数至多一，可传到范数收敛级数上，得到 $E_n(Z)=\sum_{j=1}^n2^{-j}b_j$。各 $b_j$ 的平方迹为一，而 $j\ne k$ 时由乘积迹计算 $\tau(b_jb_k)=0$，所以
$$
\|(Z-E_n(Z))\Omega\|_2^2=\sum_{j>n}4^{-j}=\frac{4^{-n}}3.
$$
故平方范数误差为 $2^{-n}/\sqrt3$。算子范数至多 $\sum_{j>n}2^{-j}=2^{-n}$。对任何有限尾段，可以在各有关因子同时选 $b_j$ 的 $+1$ 特征向量，所以这个有限尾段的算子范数等于其系数和；传到范数极限得 $\|Z-E_n(Z)\|=2^{-n}$。这里平方范数看平均二次大小，而算子范数看同一方向能累加的最大幅度。

</div>

## 第十六章

<div data-mb-solution="ch16-ex01-answer" data-mb-for="ch16-ex01">

**解。** $q_s\le q_t$ 时两投影相乘等于 $q_s$，故 $r=q_t-q_s$ 仍为投影。其迹 $t-s>0$，所以它非零且算子范数恰为 $1$。另一方面
$$
\|(q_t-q_s)\Omega\|_2^2=\tau(r^*r)=\tau(r)=t-s.
$$
因此平方范数距离为 $\sqrt{|t-s|}$，随 $t-s$ 而趋零；任意两个不同参数的算子范数距离却始终为一，所以在算子范数下该链处处不连续。

</div>

<div data-mb-solution="ch16-ex02-answer" data-mb-for="ch16-ex02">

**解。** 记 $\alpha=\tau(p)/m$。先取 $\tau(q_\alpha)=\alpha$，用 (16.1) 将它等价搬入 $p$ 下，所得投影 $p_1$ 的迹为 $\alpha$。若已切出 $k<m$ 份，剩余 $p-\sum_{i=1}^k p_i$ 仍为投影，其迹为 $(m-k)\alpha\ge\alpha$，所以比较定理允许再切一份。最后如果还有余块，其迹为零，由忠实性它只能为零，故恰好分解 $p$。每份的迹相等，再用 (16.1) 得 $p_i\sim p_j$。若 $v^*v=p_i,\ vv^*=p_j$，则 $v=p_jvp_i=pvp$，所以部分等距确在角代数内，等价不只是发生在整个 $\mathcal R$ 中。

</div>

<div data-mb-solution="ch16-ex03-answer" data-mb-for="ch16-ex03">

**解。** 若 $p\sim q$，用给出等价的部分等距及迹循环性有 $\tau(p)=\tau(q)$。又 $q\le p$ 使 $p-q$ 是正投影，因 $\tau(p-q)=0$ 且迹忠实，必有 $q=p$。这条证明不需要中心为标量。特别地在 $\mathcal R$ 中，单位投影不可能等价于真子投影，这就是这里所说的有限性。但任意有限阶矩阵代数所含的一维投影都是最小投影，而 $\mathcal R$ 的任一非零投影都能按严格更小的正迹再切一块，故不存在这样的同构。亦可由 $\mathcal R$ 包含尺寸无界的各个 $A_n$ 得到它无限维。

</div>

<div data-mb-solution="ch16-ex04-answer" data-mb-for="ch16-ex04">

**解。** 记 $T_n=\sum_{j=1}^n2^{-j}d_j$。在第 $n$ 层的基投影 $p_s$ 上，$T_n$ 的值为 $\sum_{j=1}^n2^{-j}s_j$，正好遍历 $k/2^n$（$0\le k<2^n$），且每个基投影的迹是 $2^{-n}$。所以
$$
\tau(f(T_n))=2^{-n}\sum_{k=0}^{2^n-1}f(k/2^n).
$$
同时 $\|T-T_n\|\le2^{-n}$，所有这些算子及极限的谱都在 $[0,1]$。多项式在范数收敛下的连续性，加上连续函数可在 $[0,1]$ 上以多项式一致逼近，给出 $f(T_n)\to f(T)$ 的范数收敛。再对上述等分左端 Riemann 和取极限，得到 $\tau(f(T))=\int_0^1 f(t)\,\mathrm dt$。分别取 $f(t)=t$ 和 $f(t)=t^2$，得 $\tau(T)=1/2,\ \tau(T^2)=1/3$。

</div>

<div data-mb-solution="ch16-ex05-answer" data-mb-for="ch16-ex05">

**解。** 若 $u p u^*=q$ 且 $u$ 酉，迹循环性立即给 $\tau(q)=\tau(p)$。反过来，迹相等时取 $v^*v=p,\ vv^*=q$。两个补投影也等迹，故可另取 $w^*w=I-p,\ ww^*=I-q$。初投影正交且末投影正交，使 $v^*w,w^*v,vw^*,wv^*$ 都为零，因此 $u=v+w$ 满足 $u^*u=uu^*=I$。又 $up=v$，所以 $upu^*=vv^*=q$。在 $p$ 或 $q$ 是零或单位的边界情形，对应那条零部分可直接取零，结论不变。

</div>

## 第十七章

<div data-mb-solution="ch17-ex01-answer" data-mb-for="ch17-ex01">

**解。** 令 $c=\cos\alpha,s=\sin\alpha$。有
$$
p-q=\begin{pmatrix}s^2&-cs\\-cs&-s^2\end{pmatrix},
\qquad (p-q)^2=s^2 I_2,
$$
所以范数为 $s$。引理中的 $a=qp+(1-q)(1-p)=c\begin{pmatrix}c&-s\\s&c\end{pmatrix}$。当 $\alpha<\pi/2$ 时，$a^*a=c^2 I_2$ 且 $c>0$，故极分解的酉元就是 $\begin{pmatrix}c&-s\\s&c\end{pmatrix}$，它把第一个坐标轴转到所给直线。$\alpha=\pi/2$ 时引理的严格不等式不适用，尽管这里两个投影仍同秩、确实酉等价。要得到距离一且不酉等价的例子，可以取 $I_2$ 和 $p$，它们的秩分别为二和一。

</div>

<div data-mb-solution="ch17-ex02-answer" data-mb-for="ch17-ex02">

**解。** 谱截断取 $q=\operatorname{diag}(1,0,1)$，给 $\|b-q\|=\max(0.02,0.04,0.48)=0.48$。设任意投影 $P$，在 $b$ 的第三个单位特征向量 $u$ 上有 $bu=0.52u$，且 $Pu$ 与 $(I-P)u$ 正交。故
$$
\|(b-P)u\|^2=0.48^2\|Pu\|^2+0.52^2\|(I-P)u\|^2\ge0.48^2 .
$$
因为 $u$ 是单位向量，两项投影范数平方和为一。这一估计不假设 $P$ 与 $b$ 交换，故最小距离就是 $0.48$。

</div>

<div data-mb-solution="ch17-ex03-answer" data-mb-for="ch17-ex03">

**解。** $p$ 进入第 $3$ 层后秩乘二，变为 $6$，与 $q$ 同秩，故在该层已可用酉元对齐。它们的共同迹是 $3/4$；块直和用外层未归一化迹，故类的值为 $3/2$。$A$ 自身中的投影只可能有 $[0,1]$ 中的迹，因此没有这样的代表；在 $M_2(A)$ 中的原块直和正是一个代表。若错误地用外层归一化迹，这个加法读数就会被改变。

</div>

<div data-mb-solution="ch17-ex04-answer" data-mb-for="ch17-ex04">

**解。** 对一条范数连续投影路径，在紧区间上用一致连续性将其划成有限段，使每段端点距离小于一。引理 17.1 给出逐段的酉等价，所以迹沿起终点不变。

反之，用引理 17.2 先找与两个端点各自距离小于一的有限层投影，并把它们放入共同层。对任意一对近投影，按引理 17.1 构造 $a$，令 $a_t=1+t(a-1)$。由 $\|t(a-1)\|<1$，它始终可逆。酉元 $u_t=a_t(a_t^*a_t)^{-1/2}$ 是范数连续的：$a_t,a_t^{-1}$ 有统一界，故所有正元 $a_t^*a_t$ 的谱落入同一远离零的紧区间，可以用统一多项式逼近逆平方根。于是 $u_tp u_t^*$ 是从 $p$ 到近投影的路径。两个有限层的投影迹相等，故在共同层中秩相同，取一个把它们对齐的有限矩阵酉元 $U$。有限矩阵谱分解写 $U=W\operatorname{diag}(e^{i\theta_j})W^*$，于是将相位改成 $t\theta_j$ 就有从单位到 $U$ 的连续酉路径。把前一对近投影、有限层的酉路径、后一对近投影的逆向路径接起来即可。

</div>

<div data-mb-solution="ch17-ex05-answer" data-mb-for="ch17-ex05">

**解。** 一个含幺嵌入会把三个标准秩一对角投影送成互相正交、和为 $1_A$ 的投影。三个投影由标准矩阵单位提供等价见证，所以迹相等，必须各为 $1/3$。但 $1/3\notin\mathbb Z[1/2]$，与定理 17.3 矛盾。非含幺嵌入则可直接取第 $2$ 层 $M_4(\mathbb C)$，将 $x\in M_3$ 送到 $\operatorname{diag}(x,0)$，像单位为秩三投影，迹恰为 $3/4$。

</div>

## 第十八章

<div data-mb-solution="ch18-ex01-answer" data-mb-for="ch18-ex01">

**解。** 第 $n$ 层的秩向量 $(r,s)$ 送到下一层 $(2r,3s)$，故在极限取坐标 $(r/2^n,s/3^n)$。一对这样的有理数可放到同一大层，且两个代表相同当且仅当这两坐标相同。故有序群为 $\mathbb Z[1/2]\oplus\mathbb Z[1/3]$，正锥为逐坐标非负，单位为 $(1,1)$。任一实值加法映射在两坐标上分别由其对 $(1,0)$、$(0,1)$ 的值 $\lambda,\mu$ 决定，因为乘相应素数幂可送回整数坐标。它保正且归一恰当 $\lambda,\mu\ge0$、$\lambda+\mu=1$。对应的迹是两块各取相容归一化迹后，以 $\lambda,\mu$ 加权的组合。

</div>

<div data-mb-solution="ch18-ex02-answer" data-mb-for="ch18-ex02">

**解。** $(r,s)$ 送成 $(2r+s,s)$，所以和乘二，第二项不变，$(U,V)$ 为不变量。给定任意 $(U,V)\in\mathbb Z[1/2]\oplus\mathbb Z$，在足够高的第 $N$ 层可用 $(2^N U-V,V)$ 代表；这一公式也表明等值就等价。单位在第零层秩为 $(1,1)$，坐标是 $(2,1)$。正类若非零，须有 $V\ge0$ 及 $U>0$：两项非负且至少一项非零，和必正。反向增大 $N$ 的确使 $2^N U-V\ge0$，而 $V$ 不变。正锥即上述区域再并上零。若 $V<0$，第二块从不被其他块的秩补入，因而永远不可能有正代表。

任一加法读数为 $aU+bV$，其中保正要求 $a\ge0$（令 $V=0,U>0$）；又固定 $V=1$ 并让正二进数 $U$ 趋零，得 $b\ge0$。这两个条件也充分，归一还要求 $2a+b=1$。故极端读数为 $U/2$ 和 $V$，其余是二者的凸组合。

</div>

<div data-mb-solution="ch18-ex03-answer" data-mb-for="ch18-ex03">

**解。** 第 $1$ 层的 $(2,1)$ 给 $\Sigma=1,\Delta=1$，推进一层恰得 $L(2,1)=(5,4)$，与目标同秩向量，因此等价。改成 $(6,3)$，第 $2$ 层仍有 $\Sigma=(6+3)/9=1$，所以两次的迹都是 $1/2$；但 $\Delta$ 由 $1$ 变成 $3$，不能在任何更高层补救，故不稳定等价。这里“第 2 层”指 $n=2$，其块大小为 $9$，三对秩都可由该题指定层的矩阵投影实现。

</div>

<div data-mb-solution="ch18-ex04-answer" data-mb-for="ch18-ex04">

**解。** 若 $g=(\Sigma,\Delta)$、$\Sigma\ne0$，取整数 $m>2/|\Sigma|$。若 $\Sigma>0$，则 $[1_B]-mg$ 首坐标为负，不能是正类；若 $\Sigma<0$，则 $[1_B]+mg$ 首坐标为负。故有界倍数条件强迫 $\Sigma=0$，模二条件又强迫 $\Delta$ 偶。反过来，每个 $(0,2j)$ 的每个倍数加减于 $(2,0)$ 都有首坐标二，因此两个不等式成立。由正锥公式，首坐标为零的正类只能是零，不存在非零的正无穷小。

</div>

<div data-mb-solution="ch18-ex05-answer" data-mb-for="ch18-ex05">

**解。** 记 $U=(r+s)/4^n$、$V=(r-s)/2^n$。嵌入使和乘四、差乘二，所以这两项在各层兼容。任意两个二进数 $(U,V)$ 都能在充分大的 $N$ 以
$$
\left(\frac{4^N U+2^N V}{2},\frac{4^N U-2^N V}{2}\right)
$$
实现，因为两项分子中的 $4^NU$、$2^NV$ 都可以同时变为偶整数，不会留下模二限制。公式也说明两坐标区分极限类。群为 $\mathbb Z[1/2]\oplus\mathbb Z[1/2]$，单位为 $(2,0)$。当 $U>0$，$4^N U$ 最终超过 $|2^N V|$，给出非负代表；当 $U<0$ 或 $U=0,V\ne0$ 时不可能有非负代表。因此正锥是 $U>0$ 再并上零。

对相容迹权重，两项之和由单位归一得 $4^{-n}$；两项之差在从 $N$ 层回到 $n$ 层时乘 $2^{N-n}$，绝对值因此至多 $2^{N-n}4^{-N}\to0$。故两项相等且各为 $(2\cdot4^n)^{-1}$，这是确实相容的权重，给出唯一迹读数 $U/2$。

</div>

## 第十九章

<div data-mb-solution="ch19-ex01-answer" data-mb-for="ch19-ex01">

**练习 19.1 题解。** 若 $j\ge5$，$S^3(S^*)^5 e_j=e_{j-2}$，与 $(S^*)^2$ 相同；若 $j\le4$，前一个乘积为零，其中 $j=0,1$ 时后一个也为零，$j=2,3,4$ 时后一个分别给出 $e_0,e_1,e_2$。故差为 $-E_{0,2}-E_{1,3}-E_{2,4}$，秩三。反序 $(S^*)^5S^3=(S^*)^2$，既可用 $(S^*)^3S^3=I$ 化简，也符合反解析符号在左的精确乘法条件，故差为零。

</div>

<div data-mb-solution="ch19-ex02-answer" data-mb-for="ch19-ex02">

**练习 19.2 题解。** $P_0$ 有限秩，故符号为 $\varphi(e^{it})=3-2\cos t$，其最大模是五（在 $t=\pi$ 取得），所以 (19.5) 给出 $\|A\|_{\mathrm{ess}}=5$。紧算子的本质范数为零，故此算子不紧。而 $Ae_0=-e_0-e_1$，其范数为 $\sqrt2$，在 $e_0$ 上的内积读数为 $-1$；两者都不是本质范数。要接近最大值，需要在 $z=-1$ 处的贴边向量；它们弱趋于零，看不见固定的 $P_0$。

</div>

<div data-mb-solution="ch19-ex03-answer" data-mb-for="ch19-ex03">

**练习 19.3 题解。** 对秩一算子 $F:x\mapsto\langle x,v\rangle u$，$Q_NFQ_N$ 的两个向量变成 $Q_Nu,Q_Nv$。由 $Q_Nu\to u$、$Q_Nv\to v$ 及秩一范数公式 $\|F\|=\|u\|\|v\|$，得到 $\|F-Q_NFQ_N\|\to0$。对有限秩算子相加即得。对一般紧 $K$，给定 $\varepsilon>0$ 先取有限秩 $F$ 使 $\|K-F\|<\varepsilon$，于是
$$
\|K-Q_NKQ_N\|\le 2\varepsilon+\|F-Q_NFQ_N\|.
$$
令 $N\to\infty$ 再令 $\varepsilon\to0$。每个 $Q_NKQ_N$ 只含 $0\le i,j\le N$ 的矩阵块，故为所述有限线性组合。

</div>

<div data-mb-solution="ch19-ex04-answer" data-mb-for="ch19-ex04">

**练习 19.4 题解。** 压缩有界乘法，给出 $\|T_\chi\|\le1$。若 $T_\chi=T_f+K$，其中 $f$ 连续、$K$ 紧，用任何开半圆内点 $\zeta$ 的 $k_{\rho,\zeta}$ 取内积极限，紧项消失，(19.4) 给出 $f(\zeta)=\chi(\zeta)$。具体为整个右开半圆取一、左开半圆取零；从两侧趋近 $i$ 得到互异的极限，违背 $f$ 的连续性。故不存在这种分解，$T_\chi\notin\mathcal T$。不需要在跳点给 $\chi$ 人为选取一个值。

</div>

<div data-mb-solution="ch19-ex05-answer" data-mb-for="ch19-ex05">

**练习 19.5 题解。** $T_p=I+S$，故
$$
T_p^*T_p=2I+S+S^*=T_{|p|^2},\qquad
T_pT_p^*=2I+S+S^*-P_0.
$$
第一式利用 $S^*S=I$，也可由解析右因子的乘法规则得到；第二式因 $SS^*=I-P_0$ 多出负的秩一偏差。两个算子共有连续符号 $2+2\cos t$，所以本质范数同为四。作为核对，$T_p^*T_p-T_pT_p^*=P_0\ge0$，与单边位移的边界方向一致。

</div>

## 第二十章

<div data-mb-solution="ch20-ex01-answer" data-mb-for="ch20-ex01">

**练习 20.1 题解。** 两个根中只有 $\tfrac12$ 在单位圆内，又有两个负次幂，故 $w=1-2=-1$。由 (20.1) 与 (20.2)，指数为一，核一维、余核零。展开符号得 $\varphi(z)=1-\tfrac52 z^{-1}+z^{-2}$。若 $x=\sum_{j\ge0}x_je_j$ 在核中，则
$$
x_j-\tfrac52x_{j+1}+x_{j+2}=0\qquad(j\ge0).
$$
特征根为 $\tfrac12$ 与 $2$，两支初始序列线性无关并张成所有解；平方可和只允许衰减根，故核由 $\sum_{j\ge0}2^{-j}e_j$ 张成。直接代入也验证各行，包括 $j=0$ 的首行，均为零。

</div>

<div data-mb-solution="ch20-ex02-answer" data-mb-for="ch20-ex02">

**练习 20.2 题解。** 沿 $z+s z^{-1}/2$ 从 $s=1$ 连到 $s=0$，由两项绝对值的差至少为 $1/2$，不会穿零。绕数为一，指数为负一，纯算子的核为零且余核一维。伴随是 $S^*+S/2$，令 $a_{-1}=0$，核方程为 $a_{j+1}+a_{j-1}/2=0$。从 $a_0=1$ 出发，所有奇数位为零，偶数位 $a_{2j}=(-1/2)^j$，平方和有限，给出向量 $\sum_{j\ge0}(-1/2)^j e_{2j}$。首行迫使 $a_1=0$，递推没有第二个自由参数。

</div>

<div data-mb-solution="ch20-ex03-answer" data-mb-for="ch20-ex03">

**练习 20.3 题解。** 精确乘法给出 $A=T_{|1-z|^2}=(I-S)^*(I-S)$。若 $Ax=0$，取与 $x$ 的内积知 $(I-S)x=0$；逐坐标有 $x_0=0$ 且 $x_j=x_{j-1}$，所以 $x=0$。由于 $A=A^*$，像的正交补为零，故像稠密。取
$$
x_N=\frac{\sum_{j=0}^N e_j}{\sqrt{N+1}},
$$
则 $\|x_N\|=1$ 而 $(I-S)x_N=(e_0-e_{N+1})/\sqrt{N+1}$。于是 $\|Ax_N\|\le2\sqrt{2/(N+1)}\to0$。若像闭，单射 $A$ 到其像为有界双射，逆应有界，单位向量不能这样趋于零像，矛盾。这也与符号在 $z=1$ 有零点、算子非 Fredholm 一致。

</div>

<div data-mb-solution="ch20-ex04-answer" data-mb-for="ch20-ex04">

**练习 20.4 题解。** 不可能。$S+K$ 的符号是 $z$，故指数恒为负一；可逆算子却有指数零。若有保幺代数截面 $s$，则 $s(z)s(z^{-1})=s(z^{-1})s(z)=I$，所以 $s(z)$ 可逆。不需要 $s$ 保持伴随。因 $\sigma(s(z))=z$，必有 $s(z)=S+K$，已知不能可逆，矛盾。线性提升 $\varphi\mapsto T_\varphi$ 并不受此结论禁止，因为它不保持一般乘法。

</div>

<div data-mb-solution="ch20-ex05-answer" data-mb-for="ch20-ex05">

**练习 20.5 题解。** $\varphi$ 处处不为零，并有周期连续对数 $\cos t+i\cos t$，故绕数为零。于是 $T_\varphi$ 的核与余核均为零，且由定理 20.2 像闭，故其为有界可逆算子。乘上 $z^2$ 后符号仍无零点，但绕数增到二；所以 $T_{z^2\varphi}$ 仍单射且像闭，值域余维变为二。即使原符号一般不是正实函数，可逆性仍由这个零绕数和单侧缺陷判定得到。

</div>

## 第二十一章

<div data-mb-solution="ch21-ex01-answer" data-mb-for="ch21-ex01">

**解。** $W=L_{12}L_{21}^*$ 先删首词 $21$ 再添 $12$，所以新基向量为 $e_{122},e_{1211},0,0$。由 $L_{12}^*L_{12}=L_{21}^*L_{21}=I$，得 $W^*W=L_{21}L_{21}^*$、$WW^*=L_{12}L_{12}^*$。前一个投到以 $21$ 开头的词，后一个投到以 $12$ 开头的词；它们不是单位，因为例如空词不属于这两个值域。

</div>

<div data-mb-solution="ch21-ex02-answer" data-mb-for="ch21-ex02">

**解。** 直接计算 $I-\sum_i V_i V_i^*=P_\varnothing\otimes I_{\mathbb C^m}$，故 $D=\mathbb Ce_\varnothing\otimes\mathbb C^m$。第 $n$ 个 $R_n$ 投到长度至少为 $n$ 的词张成的子空间再张量 $\mathbb C^m$，任何非零向量都有某个有限长度坐标非零，故交为零。若有酉映射同时共轭每个 $V_i$，也共轭这一缺口投影，从而保持其秩 $m$；不同 $m$ 因此不可能。

</div>

<div data-mb-solution="ch21-ex03-answer" data-mb-for="ch21-ex03">

**解。** 每个 $V_i$ 把标准基单射到自身的一类基向量，故等距。其值域对应模 $d$ 的余数 $i-1$，这些余类互不交且齐全，故 $V_i^*V_j=\delta_{ij}I$ 且 $\sum V_iV_i^*=I$。按词 $\mu=\mu_1\cdots\mu_n$ 作用后的下标是
$$
d^n k+\sum_{j=1}^n d^{j-1}(\mu_j-1).
$$
不同词枚举模 $d^n$ 的全部余数，所以每个 $R_n=I$。Wold 分解的词树部分为零，Cuntz 部分就是原空间。

</div>

<div data-mb-solution="ch21-ex04-answer" data-mb-for="ch21-ex04">

**解。** 枚举互不相同的词 $w_n$，$e_{w_n}$ 弱趋零，而紧算子 $K$ 把这组弱零有界向量送到范数趋零（否则取范数收敛的子列，其弱极限仍只能为零）。因 $L_i$ 等距，得 $\|L_i+K\|\ge\limsup_n\|(L_i+K)e_{w_n}\|=1$。取 $K=0$ 给反向界，故本质范数恰为一。空词投影是有限秩，在定义本质范数的下确界里取 $K=-P_\varnothing$ 即得零。

</div>

<div data-mb-solution="ch21-ex05-answer" data-mb-for="ch21-ex05">

**解。** 词长分别是二与一，故一般公式给 $r^3V_{12}V_2^*$。记压缩映射为 $\Phi_r$，则 $\Phi_r(L_1^*L_1)=\Phi_r(I)=I$。另一方面 $\Phi_r(L_1^*)\Phi_r(L_1)=r^2V_1^*V_1=r^2 I$。只要 $r<1$ 且空间非零，两者不同。径向压缩保范数界，不等于保乘法；词关系给出的星同态对应取径向极限后的值。

</div>

## 第二十二章

<div data-mb-solution="ch22-ex01-answer" data-mb-for="ch22-ex01">

**解。** 第二层有
$$
S_1S_2^*=e_{11,21}^{(2)}+e_{12,22}^{(2)} .
$$
按规定顺序，非零项是普通 $4$ 阶矩阵的 $(1,3),(2,4)$ 两处，各取 1。$S_1S_1^*$ 则是 $e_{11,11}^{(2)}+e_{12,12}^{(2)}$，有两个对角单位，归一化迹为 $2/4=1/2$，与第一层的一半相同。

</div>

<div data-mb-solution="ch22-ex02-answer" data-mb-for="ch22-ex02">

**解。** $a$ 中两项的词长差为 $1,-1$，平均后皆为零。但
$$
a^*a=I+S_1^*S_2^*+S_2S_1+S_2S_2^*,\qquad
\mathbb E_\gamma(a^*a)=I+S_2S_2^* .
$$
这个正元素的矩阵核迹是 $1+1/d$，因为 $S_2S_2^*$ 是第一层秩一投影。若期望可乘，就会等于 $\mathbb E_\gamma(a)^*\mathbb E_\gamma(a)=0$；实际并非如此。

</div>

<div data-mb-solution="ch22-ex03-answer" data-mb-for="ch22-ex03">

**解。** 定义 $\omega=\tau\circ\mathbb E_\gamma$，其中 $\tau$ 是固定点核的归一化迹。圆周测度不变给 $\mathbb E_\gamma\gamma_z=\mathbb E_\gamma$，故 $\omega\gamma_z=\omega$。若词长不同，平均为零；若长度同为 $n$，即是第 $n$ 层的矩阵单位，迹为 $\delta_{\mu,\nu}d^{-n}$。所以可统一写成 $\omega(S_\mu S_\nu^*)=\delta_{\mu,\nu}d^{-|\mu|}$。其中 $\omega(S_i^*S_i)=1$、$\omega(S_iS_i^*)=1/d$，两者不等，故 $\omega$ 不是迹。

</div>

<div data-mb-solution="ch22-ex04-answer" data-mb-for="ch22-ex04">

**解。** 若 $\pi$ 是到非零有限维 Hilbert 空间算子代数的含幺表示，每个 $\pi(S_i)^*\pi(S_i)=I$，所以 $\pi(S_i)$ 是等距且满射，故 $\pi(S_i)\pi(S_i)^*=I$。于是 Cuntz 的求和关系给 $dI=I$，与 $d\ge2$ 矛盾。不需要规范作用；仅原始算子等式已经排除了这种表示。

</div>

<div data-mb-solution="ch22-ex05-answer" data-mb-for="ch22-ex05">

**解。** 对中心元素 $x$ 和任意 $\eta>0$，取某个矩阵层内的 $b$ 满足 $\|x-b\|<\eta$。对该层每个酉 $u$，由 $uxu^*=x$ 得 $\|ubu^*-b\|\le2\eta$。先平均所有对角符号矩阵的共轭，非对角矩阵元因正负配对而消失；再平均置换共轭，所有对角元化为同一个归一化迹。总平均是该层酉共轭的有限凸组合，因此 $\|\tau(b)I-b\|\le2\eta$，从而 $x$ 到标量的距离至多 $3\eta$。让 $\eta$ 趋零且标量子空间范数闭，故 $x$ 为标量。若固定点核中的酉 $U$ 能实施 $\gamma_z$，因为 $\gamma_z$ 在核上恒等，$U$ 必同核中一切元素交换，因而为标量。标量共轭恒等，但 $z\ne1$ 时 $\gamma_z$ 会改变非零的 $S_i$，矛盾。

</div>

## 第二十三章

[返回章末习题](23_cuntz_word_compression_simplicity_and_pure_infiniteness.md#习题)

<div data-mb-solution="ch23-ex01-answer" data-mb-for="ch23-ex01">

**解。** 从 $w=11211$ 删去开头一个与两个字母，分别得 $1211$ 和 $211$。所以 $S_w^*S_1 S_{11}^* S_w=S_{1211}^*S_{211}=0$，因为两个后缀一开始就不同。对另一项，$2$ 不是 $w$ 的前缀，故 $S_2^*S_w=0$，从而 $S_w^* S_1 S_2^* S_w=0$。但后一项的两词同长，是零度项，这里的零来自具体字母不匹配，不是引理 23.1 对不同长度的一般结论。例如也是零度的 $S_1S_1^*$ 在同一压缩下给出 $1$。

</div>

<div data-mb-solution="ch23-ex02-answer" data-mb-for="ch23-ex02">

**解。** 规范平均去掉 $S_1+S_1^*$，剩下的是一层矩阵中的秩一正交投影，单位特征向量系数为 $(1/\sqrt2,1/\sqrt2)$，最大特征值一。取 $V=(S_1+S_2)/\sqrt2$，则 $V^*S_1=1/\sqrt2$，因此
$$
V^*bV=1+\tfrac18(S_1+S_2+S_1^*+S_2^*).
$$
$w=121$ 是 $M=1$ 的标记词，四个非零度的项全被消去，而单位被等距夹乘后仍为单位。故所求 $S_w^*V^*bVS_w=1$。

</div>

<div data-mb-solution="ch23-ex03-answer" data-mb-for="ch23-ex03">

**解。** 取 $X=S_1$。第一项夹乘后给 $1$，第二项因 $S_2^*S_1=0$ 而消失，所以 $X^*aX=1$。两个值域投影互相正交，故 $a^{1/2}=S_1S_1^*+\sqrt t\,S_2S_2^*$，以及 $Y=a^{1/2}X=S_1$。于是 $q=S_1S_1^*$，两部分等距算子 $T_i=S_1 S_i S_1^*$（$i=1,2$）初投影皆为 $q$，终投影为 $S_{11}S_{11}^*$ 和 $S_{12}S_{12}^*$。它们有不同的同长度前缀，因此正交，并且都不超过 $q$；即使 $t=0$，这仍构造了同样的两份投影。

</div>

<div data-mb-solution="ch23-ex04-answer" data-mb-for="ch23-ex04">

**解。** 真空投影的像是 $\mathbb C e_\varnothing$，所以 $AP_\varnothing B$ 的像包含在 $\mathbb C A e_\varnothing$，维数不超过一。词空间维数无限，单位的像不是这样的一维空间。对任意有限秩正元 $a$，同样有 $\operatorname{ran}(AaB)\subseteq A(\operatorname{ran}a)$，因此它的秩不超过 $\operatorname{rank} a$；没有夹乘能将它变成单位。阻碍只看像的维数，并不是因为少找了一个合适的标记词。

</div>

<div data-mb-solution="ch23-ex05-answer" data-mb-for="ch23-ex05">

**解。** 星同态的核是闭双侧理想。非零星同态不可能以整个 $\mathcal O_d$ 为核，故由定理 23.2，核只能为零。即使同态不事先指定保单位，非零仍足以得出忠实性。若有归一化迹态 $\tau$，对每个等距算子有
$$
\tau(S_i S_i^*)=\tau(S_i^*S_i)=\tau(1)=1.
$$
但 $\sum_i S_iS_i^*=1$，取迹便得到 $1=d$，与 $d\ge2$ 矛盾。圆周平均送到的归一化迹仅是固定点核上的迹，不会变成全代数的迹。

</div>

## 第二十四章

[返回章末习题](24_cuntz_toeplitz_kms_and_gibbs_critical_temperature.md#习题)

<div data-mb-solution="ch24-ex01-answer" data-mb-for="ch24-ex01">

**解。** 此时 $e^{-\beta}=1/5$，$q=3/5<1$，词空间的 Gibbs 态存在；真空权 $1-q=2/5$。$L_2 L_2^*$ 与 $L_{12}L_{12}^*$ 的前缀长度分别为一和二，故对应值为 $1/5$ 和 $1/25$。在 $\mathcal O_3$，三个生成元的值域投影之和是单位。如果沿用这个逆温，每项由 KMS 等式都必须有期望 $1/5$，总和 $3/5$ 不等于一，因此没有这样的态。

</div>

<div data-mb-solution="ch24-ex02-answer" data-mb-for="ch24-ex02">

**解。** KMS 等式施于 $a=L_{12},b=L_{21}^*$，给出 $\omega(L_{12}L_{21}^*)=e^{-2\beta}\omega(L_{21}^*L_{12})=0$，最后一项因不同的同长词正交而为零。另一方面令 $\xi=(e_{12}+e_{21})/\sqrt2$，取其向量态 $\chi$。两个基向量全在长度二的空间上，实施规范作用的酉 $e^{itN}$ 在 $\xi$ 上只乘相位，故 $\chi$ 规范不变。但 $L_{12}L_{21}^*$ 把 $e_{21}$ 送到 $e_{12}$，把 $e_{12}$ 送到零，因而 $\chi(L_{12}L_{21}^*)=1/2$。所以规范不变本身不能给出同长度非对角词项的 KMS 权重。

</div>

<div data-mb-solution="ch24-ex03-answer" data-mb-for="ch24-ex03">

**解。** 这里 $q=2/4=1/2$，三字母前缀 $121$ 的概率为 $(1/4)^3=1/64$。整词恰为 $121$ 的概率是 $(1-q)(1/4)^3=1/128$。长度三的空间里有 $2^3=8$ 个词，单词概率相同，故该层概率为 $8/128=1/16$，和 $(1-q)q^3$ 一致。这三问分别在求一个前缀圆柱投影、一个秩一投影和一整层有限秩投影的期望，因此数值不应相同。

</div>

<div data-mb-solution="ch24-ex04-answer" data-mb-for="ch24-ex04">

**解。** 真空权 $1-q=1/3$，故 $q=2/3$，$3e^{-\beta}=q$ 给 $e^{-\beta}=2/9$，即 $\beta=\log(9/2)$。长度分布是几何分布，平均词长度 $q/(1-q)=2$。其尾
$$
\sum_{k=4}^\infty(1-q)q^k=q^4=\frac{16}{81}.
$$
真空投影在 Cuntz 商中为零，但此态给它的值是 $1/3$，因此不能通过商下降。

</div>

<div data-mb-solution="ch24-ex05-answer" data-mb-for="ch24-ex05">

**解。** 在词基下 $\rho_\beta$ 对角，若 $K=R_n K R_n$，迹的求和只在长不超过 $n$ 的词上出现。每个对角矩阵元绝对值不超过 $\|K\|$，所以
$$
|\omega_\beta(K)|\le\|K\|\sum_{k=0}^n(1-q)q^k
=\|K\|(1-q^{n+1}).
$$
对于固定 $n$，这个值在 $q\uparrow1$ 时趋零。对于任意紧算子 $K$，有 $R_n K R_n\to K$ 的范数收敛：先以有限秩算子逼近，$R_n\to1$ 的强收敛在固定有限维像空间（以及伴随的像空间）上一致，故对该有限秩算子可截断左右两侧，再用 $\|R_n\|\le1$ 控制逼近误差。因此态范数一使截断误差可在所有 $\beta$ 下一致地做得任意小，故 $\omega_\beta(K)\to0$。但对任意给定字母 $i$，$L_iL_i^*$ 的值为 $e^{-\beta}\to1/d$，它不是紧投影，所以上述消失规律没有被违反。

</div>

## 第二十五章

[返回章末习题](25_integer_crossed_products_and_fejer_coefficients.md#习题)

<div data-mb-solution="ch25-ex01-answer" data-mb-for="ch25-ex01">

**解。** $x^*=U^{-2}a^*+Ub^*$。按式 (25.1) 展开，
$$
x^*x=\alpha^{-2}(a^*a)+\alpha(b^*b)
      +\alpha^{-2}(a^*b)U^{-3}+\alpha(b^*a)U^3.
$$
前两个乘积的整数次分别为 $-2+2$ 和 $1-1$，均贡献给 $E(x^*x)$。后两项互为对合：$\alpha^{-2}(a^*b)U^{-3}$ 的对合是 $\alpha^3(\alpha^{-2}(b^*a))U^3$，确为列出的第 $3$ 次项。

</div>

<div data-mb-solution="ch25-ex02-answer" data-mb-for="ch25-ex02">

**解。** 将有限和在相应整坐标之间压缩，第 $(j,k)$ 块为 $\pi_0(\alpha^{-j}(a_{j-k}))$，两次映射都是等距的，故块的范数为 $\|a_{j-k}\|$，不超过整个算子的范数。这对每个系数都给 $\|a_n\|\le\|x\|$。对只有一个项的 $aU^n$，右乘幺正 $U^{-n}$ 后恰为 $a$，故两者范数相等，也可由通用范数上界和该块的下界一同看出。

</div>

<div data-mb-solution="ch25-ex03-answer" data-mb-for="ch25-ex03">

**解。** $N>m$ 时所有旧项仍出现，但权重少了 $|n|/N$，所以
$$
\|\sigma_N(x)-x\|\le\frac1N\sum_{|n|\le m}|n|\,\|a_n\|.
$$
例如 $x=aU^{-2}+b+cU$，则 $\sigma_N(x)-x=-2aU^{-2}/N-cU/N$（$N>2$），常数项系数 $b$ 完全不变。这也说明上界并不把只需恢复一次的常数项算进去。

</div>

<div data-mb-solution="ch25-ex04-answer" data-mb-for="ch25-ex04">

**解。** $W$ 是两个幺正元的乘积，仍幺正；对任意 $a\in A$，
$$
WaW^*=v^*UaU^*v=v^*\alpha(a)v=a .
$$
故 $W$ 与 $A$ 交换。因为 $v\in A$，有 $U=vW$，所以 $A,W$ 生成的闭代数含原来的全部生成元；反向 $W=v^*U$ 已在原代数中，两者一致。此论证不需要假定任意 $\alpha$ 都内实现。

</div>

<div data-mb-solution="ch25-ex05-answer" data-mb-for="ch25-ex05">

**解。** 取 $A$ 的忠实含幺表示 $\pi$，令协变幺正元为恒等 $I$；由于 $\alpha$ 为恒等，它满足关系。通用的 $U-1$ 送到零，但在交叉积中 $E((U-1)U^{-1})=1$，故 $U-1\ne0$。在这个表示的像上，限制相容圆周作用会把同一元 $I$ 同时变成 $I$（因为它来自系数代数的单位）和 $zI$（因为它也来自 $U$）。当 $z\ne1$ 这是矛盾，故所需的相容性不存在。

</div>

## 第二十六章

[返回章末习题](26_rotation_algebras_simplicity_traces_and_matrix_images.md#习题)

<div data-mb-solution="ch26-ex01-answer" data-mb-for="ch26-ex01">

**解。** 反复用交换关系（亦可用逆关系处理负指数）得 $U^b V^c=\lambda^{bc}V^c U^b$，所以乘积为 $\lambda^{bc}V^{a+c}U^{b+d}$。对合给 $U^{-b}V^{-a}=\lambda^{ab}V^{-a}U^{-b}$。当 $b\ne0$ 时期望已为零；当 $b=0$ 时对圆周字符 $z^a$ 的积分只有 $a=0$ 为一，其余为零。因此规范迹只在 $a=b=0$ 返回一。

</div>

<div data-mb-solution="ch26-ex02-answer" data-mb-for="ch26-ex02">

**解。** 由共轭恒等式，平均等于 $fU^n$ 乘 $\frac1N(1-\lambda^{-nN})/(1-\lambda^{-n})$。其范数不超过 $2\|f\|/(N|1-\lambda^{-n}|)$，因为 $U^n$ 幺正。无理性只保证每个固定非零 $n$ 的分母不为零；$\lambda^n$ 又随 $n$ 在圆周稠密，故会有任意接近一的非零次幂。证明范数收敛时应先对有限和逐项处理，再用收缩性做范数逼近。

</div>

<div data-mb-solution="ch26-ex03-answer" data-mb-for="ch26-ex03">

**解。** 取
$$
P_j=\frac1q\sum_{m=0}^{q-1}\lambda^{jm} V_0^m .
$$
在 $e_k$ 上它给平均 $\frac1q\sum_m\lambda^{(j-k)m}$，在 $k=j$ 时等于一，在其他位置为零，故为 $j$ 处投影。于是 $U_0^{i-j}P_j$ 只把 $e_j$ 送到 $e_i$，杀掉其他基向量，正是第 $(i,j)$ 个矩阵单位。这个计算同样包含 $q=1$。

</div>

<div data-mb-solution="ch26-ex04-answer" data-mb-for="ch26-ex04">

**解。** 用 $U',V'$ 表示 $A_{-\theta}$ 的生成元，则 $U'V'(U')^*=\lambda^{-1}V'$，取对合得到 $U'(V')^*(U')^*=\lambda(V')^*$。故 $U\mapsto U'$、$V\mapsto(V')^*$ 满足 $A_\theta$ 的通用关系，给出含幺同态；反向同样固定第一个元、把第二个元取对合，两次复合恢复生成元，所以为同构。无理时把对方的规范迹拉回仍是迹态，由唯一性即为本方规范迹。

</div>

<div data-mb-solution="ch26-ex05-answer" data-mb-for="ch26-ex05">

**解。** 非零含幺有限维表示中，$U_0,V_0$ 都是某个正维数 $r$ 上的幺正矩阵，且 $U_0V_0=\lambda V_0U_0$。取行列式得 $\det U_0\det V_0=\lambda^r\det V_0\det U_0$。两个行列式非零，所以 $\lambda^r=1$，与无理性矛盾。若表示不含幺，其单位像是一个投影，表示在该投影的像上成为含幺，在正交补上全零；非零表示仍给出正维数含幺表示，故同样不可能。

</div>


## 第二十七章

[返回章末习题](27_six_term_k_theory_and_toeplitz_defect_index.md#习题)

<div data-mb-solution="ch27-ex01-answer" data-mb-for="ch27-ex01">

**解 27.1。** 由 $(S^*)^mS^m=1$ 和 $(S^*)^nS^n=1$，
$$
v^*v=S^n(S^*)^n,\qquad vv^*=S^m(S^*)^m.
$$
这两个投影分别只保留坐标从 $n$、从 $m$ 开始的部分。若 $\{e_j\}_{j\ge0}$ 是标准正交基，$1-v^*v$ 投到 $\operatorname{span}\{e_0,\ldots,e_{n-1}\}$，$1-vv^*$ 投到 $\operatorname{span}\{e_0,\ldots,e_{m-1}\}$；指标为零时对应零空间。两个秩是 $n,m$。符号有 $\sigma(S^*)=\bar z$，故 $\sigma(v)=z^{m-n}$。缺陷公式给
$$
\partial_1[z^{m-n}]=(n-m)[P_0].
$$
这里绕数是 $m-n$，指标是它的负值，不应把两个缺陷的次序倒过来。

</div>

<div data-mb-solution="ch27-ex02-answer" data-mb-for="ch27-ex02">

**解 27.2。** 两个正交投影 $p$ 与 $1-p$ 消去所有交叉项，所以
$$
v^*v=p\otimes1+(1-p)\otimes1=1,\qquad
vv^*=p\otimes SS^*+(1-p)\otimes1.
$$
商符号是 $zp+1-p$；它在 $p$ 的像上乘 $z$，在其正交补上是单位，故为酉。其初始缺陷为零，值域缺陷恰是 $p\otimes P_0$，秩为 $r$。在矩阵稳定化识别 $K_0(M_k(\mathcal K))\cong K_0(\mathcal K)$ 下，边界为 $-r[P_0]$。也可以用行列式核对：商酉绕数为 $r$，所以边界为负的 $r$ 倍。

</div>

<div data-mb-solution="ch27-ex03-answer" data-mb-for="ch27-ex03">

**解 27.3。** 取 $h_t=(1-t)h+tp_1$，其中 $0\le t\le 1$。每个 $h_t$ 自伴，故 $u_t=\exp(2\pi i h_t)$ 是酉；范数连续性来自有界区间上指数幂级数的一致收敛。商映射始终给 $q(h_t)=p$，而 $\exp(2\pi i p)=1+(e^{2\pi i}-1)p=1$，所以 $u_t-1\in M_k(J)$。两端分别为 $\exp(2\pi i h)$ 与 $\exp(2\pi i p_1)=1$，于是给出所求的理想加幺中的零同伦。

</div>

<div data-mb-solution="ch27-ex04-answer" data-mb-for="ch27-ex04">

**解 27.4。** 对投影 $p$、酉 $u$，矩阵放大后的 $s(p)$、$s(u)$ 分别已经是同类的提升。投影的指数是单位，酉的两个缺陷均为零，故 $\partial_0=\partial_1=0$。六项列现在分别缩成
$$
0\to K_j(J)\xrightarrow{i_*}K_j(D)\xrightarrow{q_*}K_j(Q)\to0 .
$$
因 $q_*s_*=\mathrm{id}$，任意 $x$ 可唯一写成 $i_*(y)+s_*(q_*x)$：相减后进到 $\ker q_*=\operatorname{im}i_*$，并用 $i_*$ 的单射性得唯一性。这证明直和分裂。Toeplitz 扩张却有 $\partial_1[z]=-[P_0]\ne0$，所以不存在这种截面。

</div>

<div data-mb-solution="ch27-ex05-answer" data-mb-for="ch27-ex05">

**解 27.5。** $P_m$ 是从第 $m$ 项起的坐标投影，故 $1-P_m$ 在紧理想中秩为 $m$，给 $m[P_0]$。在 $\mathcal T$ 中，$S^m$ 的初始投影是 $1$、值域投影是 $P_m$，所以 $[P_m]=[1]$。又因为 $P_m$ 与 $1-P_m$ 正交且相加为 $1$，故 $[1-P_m]=[1]-[P_m]=0$。前一个等式的等价算子 $S^m$ 不属于紧理想，不能在那里借它消掉紧投影；两种答案正对应包含映射 $i_*$ 为零。

</div>

## 第二十八章

[返回章末习题](28_pimsner_voiculescu_toeplitz_extension_and_rotation_k_groups.md#习题)

<div data-mb-solution="ch28-ex01-answer" data-mb-for="ch28-ex01">

**解 28.1。** 左乘 $v$ 时，$S E_{ij}=E_{i+1,j}$，同时第一因子左乘 $U$，使左指数从 $i$ 变到 $i+1$，所以
$$
v\Theta(a\otimes E_{ij})=\Theta(a\otimes E_{i+1,j}).
$$
右乘 $S^*$ 将 $E_{ij}$ 变成 $E_{i,j+1}$，第一因子右乘 $U^*$，其右指数从 $-j$ 变成 $-(j+1)$，故
$$
\Theta(a\otimes E_{ij})v^*=\Theta(a\otimes E_{i,j+1}).
$$
右乘 $S$ 是反向移动右坐标：在 $j\ge1$ 时为 $E_{i,j-1}$，而右指数变为 $-j+1$；当 $j=0$ 时，值域中不含 $e_0$ 的 $S$ 使 $E_{i0}S=0$。所以
$$
\Theta(a\otimes E_{ij})v=
\begin{cases}
\Theta(a\otimes E_{i,j-1}),&j\ge1,\\
0,&j=0.
\end{cases}
$$

</div>

<div data-mb-solution="ch28-ex02-answer" data-mb-for="ch28-ex02">

**解 28.2。** $K_0(A)=\mathbb Z^4$ 的标准基是四个坐标投影，$K_1(A)=0$。设 $C$ 是循环置换矩阵，则 $1-C^{-1}$ 的核是常向量 $\mathbb Z\cdot(1,1,1,1)$。像由相邻坐标向量的差生成，正是坐标和为零的整数向量：例如任一 $x$ 若 $\sum_{k=1}^4 x_k=0$，可写成 $\sum_{k=1}^3 x_k(e_k-e_4)$，每个 $e_k-e_4$ 又由相邻差相加得到。余核以坐标和识别为 $\mathbb Z$，于是六项列给
$$
K_0(B)=\mathbb Z,\qquad
\partial_1:K_1(B)\cong\mathbb Z\cdot(1,1,1,1).
$$
单位从 $A$ 的四坐标全一投影来，其坐标和是 $4$，故 $[1_B]=4$（以任一坐标投影的像作生成元）。$U$ 的提升 $v$ 为等距，值域缺陷为角单位，故 $\partial_1[U]=-(1,1,1,1)$，实现酉本身也生成 $K_1(B)$。

</div>

<div data-mb-solution="ch28-ex03-answer" data-mb-for="ch28-ex03">

**解 28.3。** 反射固定单位，作用在 $K_0(C(\mathbb T))$ 上为恒等；它把坐标酉 $z$ 变为 $\bar z$，作用在 $K_1$ 上为负恒等。故两个比较映射分别为 $0$ 与乘 $2$。$K_1(A)$ 上乘 $2$ 的核为零；正合性给 $K_0(B)\cong\mathbb Z$，由单位生成。另有
$$
0\to\mathbb Z/2\mathbb Z\to K_1(B)\xrightarrow{\partial_1}\mathbb Z\to0 .
$$
左项由底代数的 $[z]$ 给出，其阶恰为 $2$，不是零。实现酉的提升仍有角单位作值域缺陷，故 $\partial_1[U]=-1$；取 $-[U]$ 为右端生成元的提升可直接分裂。于是 $K_1(B)=\mathbb Z/2\mathbb Z\oplus\mathbb Z$，前者为坐标酉方向，后者为实现酉方向。

</div>

<div data-mb-solution="ch28-ex04-answer" data-mb-for="ch28-ex04">

**解 28.4。** 作用为恒等时比较映射全为零，因此正合性给
$$
0\to K_i(A)\xrightarrow{\iota_*}K_i(B)\xrightarrow{\partial_i}K_{1-i}(A)\to0,\qquad i=0,1 .
$$
这里 $\partial_i$ 依前章定义分别是指数与指标边界。因 $1_A a1_A^*=a$，以 $A$ 上的恒等表示与实现酉 $1_A$ 组成共变对，交叉积普适性给出 $r:B\to A$，满足 $r\iota=\mathrm{id}_A$。每个 $x\in K_i(B)$ 分解为 $\iota_*r_*(x)+(x-\iota_*r_*(x))$，第二项在 $\ker r_*$ 中，且两项交集为零。从 $\ker r_*$ 到 $K_{1-i}(A)$ 的边界是同构：核落在 $\operatorname{im}\iota_*$，与 $\ker r_*$ 交为零；任一右端元素取 $x$ 提升后可减去 $\iota_*r_*(x)$，不改边界且落入所需核。结论无需假设任何 K 群无挠或自由。

</div>

<div data-mb-solution="ch28-ex05-answer" data-mb-for="ch28-ex05">

**解 28.5。** 分别用两个分量上的单位和坐标酉确定两个 $\mathbb Z^2$ 基。$K_0$ 上的 $\alpha_*$ 是交换，$K_1$ 上则把 $(a,b)$ 送到 $(b,-a)$，因为只有从第一分量送入第二分量的坐标酉被反射。相应比较矩阵是
$$
I-\alpha_{*,0}^{-1}=
\begin{pmatrix}1&-1\\-1&1\end{pmatrix},
\qquad
I-\alpha_{*,1}^{-1}=
\begin{pmatrix}1&1\\-1&1\end{pmatrix}.
$$
第一矩阵的核为对角线，余核由和映射给 $\mathbb Z$。第二矩阵行列式为 $2$，核为零；它的像为坐标和偶数的向量，因为输出 $(a+b,-a+b)$ 的和为 $2b$，反解 $a=(u-v)/2$、$b=(u+v)/2$ 当且仅当输入同奇偶时为整数。所以其余核为 $\mathbb Z/2\mathbb Z$。六项列给 $K_0(B)\cong\mathbb Z$，单位类来自 $(1,1)$，在和生成元下为 $2$。同时有 $0\to\mathbb Z/2\mathbb Z\to K_1(B)\to\mathbb Z\to0$；右端为秩一自由群，序列分裂，故 $K_1(B)\cong\mathbb Z\oplus\mathbb Z/2\mathbb Z$。具体可用 $-[U]$ 提升对角生成元，因为角单位的两分量全一，给 $\partial_1[U]=-(1,1)$。

</div>


## 第二十九章

[返回章末习题](29_finite_graph_cstar_algebras_and_gauge_core.md#习题)

<div data-mb-solution="ch29-ex01-answer" data-mb-for="ch29-ex01">

**解 29.1。** 长 $n$ 的路径就是从 $d$ 个字母中取的 $n$ 位词，有 $d^n$ 只且同止于唯一顶点，所以 $B_n=M_{d^n}(\mathbb C)$，包括 $B_0=\mathbb C$。每只矩阵单位 $E_{\mu,\nu}$ 在下一层成为 $\sum_{a=1}^d E_{\mu a,\nu a}$。若把末字母放在张量乘积第二位置，这就是 $x\mapsto x\otimes I_d$；若按最后一字母分块，则是同一矩阵重复的 $d$ 份对角块。这恰是单顶点 Cuntz 规范固定代数的递增结构。

</div>

<div data-mb-solution="ch29-ex02-answer" data-mb-for="ch29-ex02">

**解 29.2。** 长度零时每个终点各有本身一条路径，计数是 $(1,1)$。每次向后添边，要把原先的列计数乘 $A^{\mathsf T}$；故长度一是 $(2,1)$，长度二是 $(3,2)$。三个有限层为 $\mathbb C^2$、$M_2(\mathbb C)\oplus\mathbb C$、$M_3(\mathbb C)\oplus M_2(\mathbb C)$。从第一顶点止的旧 $M_2$ 由两条出边各嵌入一次，分别为新 $M_3$ 内的二阶角和新 $M_2$ 的整个块。另一个旧标量块只因第二顶点有一条边去第一顶点，进入新 $M_3$ 剩下的一阶角。两个旧角在同一个新目标块里仍互相正交。

</div>

<div data-mb-solution="ch29-ex03-answer" data-mb-for="ch29-ex03">

**解 29.3。** $a$ 是 $acb$ 的前缀，消掉后 $S_a^*S_{acb}=S_{cb}$。另两条 $aba,acb$ 在第二条边已不同，消掉首边 $a$ 后用 $S_b^*S_c=0$，所以 $S_{aba}^*S_{acb}=0$。最后
$$
S_aS_a^*=S_a p_w S_a^*
=S_{ab}S_{ab}^*+S_{ac}S_{ac}^*,
$$
故所求差是 $S_{ac}S_{ac}^*$。这里要展开的是 $p_w$，因为 $w$ 是 $a$ 的终点，不是它的起点。

</div>

<div data-mb-solution="ch29-ex04-answer" data-mb-for="ch29-ex04">

**解 29.4。** 记 $a:v\to w$，$b:w\to w$。$B_0=\mathbb C p_v\oplus\mathbb C p_w$。长度一的两路都终止在 $w$，因此 $B_1=M_2$，其两个对角单位恰为 $S_aS_a^*=p_v$ 与 $S_bS_b^*=p_w$。以后每个长度 $n\ge1$ 仍只有 $a b^{n-1}$、$b^n$ 两条路径，都止于 $w$；末端相同且只有 $b$ 可接，因此各层之间是一个 $M_2$ 的同构。固定代数恰为 $M_2$。消失的是“有正长路径止于 $v$”的独立块，而不是 $v$ 的投影；后者在下一层已经成为 $w$ 块中一只基投影。

</div>

<div data-mb-solution="ch29-ex05-answer" data-mb-for="ch29-ex05">

**解 29.5。** 自环算子是单位酉，因此图代数是 $C(\mathbb T)$，顶点投影为常函数一，在 $1$ 处取值仍为一。但任一复线性 $*$-自同构 $\mathbb C\to\mathbb C$ 都固定一，因而是恒等。若能交织，作用于坐标函数 $u$ 就有 $\pi(\gamma_z(u))=\pi(zu)=z$，而像端作用给 $\beta_z(\pi(u))=\beta_z(1)=1$，矛盾于非平凡的 $z$。同时 $u-1$ 非零却被该表示杀掉，明确见到缺少规范条件时不忠实。

</div>

## 第三十章

[返回章末习题](30_graph_toeplitz_defects_and_integer_k_groups.md#习题)

<div data-mb-solution="ch30-ex01-answer" data-mb-for="ch30-ex01">

**解 30.1。** 比较映射在唯一坐标上乘 $1-d$。若 $d=1$，它是零，所以 $K_0=K_1=\mathbb Z$，单位类是 $K_0$ 的正生成元，和 $C(\mathbb T)$ 一致。若 $d=2$，该乘法为 $-1$，核和余核都零，单位类也为零。若 $d>2$，核零而余核为 $\mathbb Z/(d-1)$，单位类是整数一的像，阶恰好为 $d-1$。

</div>

<div data-mb-solution="ch30-ex02-answer" data-mb-for="ch30-ex02">

**解 30.2。** 矩阵为
$$
I-A^{\mathsf T}=\begin{pmatrix}-2&-2\\-1&-2\end{pmatrix}.
$$
第一顶点发出三条边回到自己、一条到第二顶点，所以由一份第一顶点缺陷得到 $e_1-3e_1-e_2=-2e_1-e_2$，恰是第一列；不是原矩阵取第一列去数发边。两列的关系相减给 $e_2=0$，剩 $2e_1=0$，所以余核是 $\mathbb Z/2$ 且单位类 $e_1+e_2$ 为生成元。矩阵行列式为二，整数核为零，即 $K_1=0$。

</div>

<div data-mb-solution="ch30-ex03-answer" data-mb-for="ch30-ex03">

**解 30.3。** 写 $B=I-A^{\mathsf T}=-2\begin{pmatrix}2&1\\1&2\end{pmatrix}$。在括号内先对换两行，继以第二行减第一行的两倍，再以第二列减第一列的两倍，得 $\operatorname{diag}(1,-3)$。对 $B$ 作同样操作、再调对角正号，即得 $\operatorname{diag}(2,6)$。核为零，余核为 $\mathbb Z/2\oplus\mathbb Z/6$。直接在原坐标检验 $[1]$：若 $m(1,1)^{\mathsf T}=Bz$，因 $B(1,1)^{\mathsf T}=-6(1,1)^{\mathsf T}$ 且 $B$ 可逆，唯一有理解是 $z=-(m/6)(1,1)^{\mathsf T}$。它为整数向量恰当且仅当 $6$ 整除 $m$，所以单位类的阶为六。

</div>

<div data-mb-solution="ch30-ex04-answer" data-mb-for="ch30-ex04">

**解 30.4。** 按 $(v,w)$ 排列，$I-A^{\mathsf T}=\begin{pmatrix}1&0\\-1&0\end{pmatrix}$，余核是 $\mathbb Z$ 且 $e_v=e_w$，单位类为两倍生成元；核同为 $\mathbb Z$，由 $(0,1)^{\mathsf T}$ 生成。设 $z$ 为圆周坐标，把 $p_v,p_w$ 送到两只对角矩阵单位，边 $v\to w$ 送 $e_{vw}$，自环送 $z e_{ww}$。这些满足图关系，并经常矩阵和循环坐标生成 $M_2(C(\mathbb T))$。对 $u\in\mathbb T$，用 $\operatorname{diag}(u,1)$ 共轭再将自变量 $z$ 换为 $uz$，正好在两只边上都乘 $u$，故由规范唯一性表示忠实。此模型中单位是秩二，两个顶点均为秩一；$K_1$ 由 $\operatorname{diag}(1,z)$ 的绕数一给出，与整数公式相合。

</div>

<div data-mb-solution="ch30-ex05-answer" data-mb-for="ch30-ex05">

**解 30.5。** $A=[3]$ 给 $K_0=\mathbb Z/2$，$K_1=0$，单位类是一的像。$B=\begin{pmatrix}1&2\\1&2\end{pmatrix}$ 的比较矩阵是 $\begin{pmatrix}0&-1\\-2&-1\end{pmatrix}$。两列关系为 $2e_2=0$ 和 $e_1+e_2=0$，故同样 $K_0=\mathbb Z/2$、$K_1=0$，但现在单位 $e_1+e_2$ 已在关系中为零。由 $R^{\mathsf T}$ 得的同构将第一图的一送到 $(1,2)^{\mathsf T}$ 的类，恰是第二图的非零元；不送到其单位类。实际上任何带单位代数同构都会在 $K_0$ 上保单位类，两边一个非零一个为零，故不存在这样的同构。这个推论不需要用 K 群对一般图代数作分类。

</div>


## 第三十一章

<div data-mb-solution="ch31-ex01-answer" data-mb-for="ch31-ex01">

若遗传集含 $v$，它必须含两个后继，因此是全体顶点。若不含 $v$，可任选两个 $w_i$ 的子集；但两者都选时，饱和性又迫使 $v$ 加入。所以饱和遗传集恰为 $\varnothing,\{w_1\},\{w_2\},V$。两个理想的交仍规范不变，其顶点集是两顶点集的交，即空集，所以理想交为零。两理想的闭和含两个 $w_i$ 的投影，因而由 $v$ 的出边关系也含 $p_v$，于是含全部单位元，闭和为全代数。

</div>

<div data-mb-solution="ch31-ex02-answer" data-mb-for="ch31-ex02">

删去 $w$ 及关联边后，只剩 $v$ 与单个自环 $a$，商同构于 $C(\mathbb T)$。每条 $a^j b$ 的终点是 $w$，有 $S_{a^j b}S_{a^j b}^*=S_{a^j b}p_wS_{a^j b}^*$，故在 $I_H$ 中。另一方面，$p_v$ 在删点商中是非零单位，不在 $I_H$。这一例中即便有无限多条通向理想的路径，也没有把保留自环的起点删掉。

</div>

<div data-mb-solution="ch31-ex03-answer" data-mb-for="ch31-ex03">

在强连通图中，从任一顶点都可走到每一个其他顶点。遗传集若非空，取其中一点沿路径传播就得到整个顶点集；因此只有空集与全体两个饱和遗传集，规范不变理想只能是零与全代数。单顶点单自环的图强连通，其代数是 $C(\mathbb T)$，在点 $1$ 的取值核是非零真理想。它不规范不变，故不与上面的结论冲突。

</div>

<div data-mb-solution="ch31-ex04-answer" data-mb-for="ch31-ex04">

记坐标函数为 $u(t)=t$，取 $f=u-1$。它在 $1$ 处为零，故属于所考察的理想。但 $\gamma_{-1}(f)=-u-1$，在 $1$ 处的值为 $-2$，不在该理想中。顶点投影是常数一，它在 $1$ 处的值为一而非零，所以此理想的顶点读数是空集。零理想也给空顶点集，正说明缺少规范不变性时顶点读数不再是单射。

</div>

<div data-mb-solution="ch31-ex05-answer" data-mb-for="ch31-ex05">

记原生成理想为 $J$。各生成投影规范固定，故 $J$ 规范不变；$H_J$ 饱和遗传且包含 $S$，因此包含 $S$ 的最小饱和遗传闭包 $H$。另一方面 $I_H$ 包含 $S$ 的全部投影，故 $J\subseteq I_H$，所以 $H_J\subseteq H_{I_H}=H$。两边给 $H_J=H$，分类定理遂给 $J=I_H$。也可直接看出 $J$ 在每一步传播中包含新顶点投影，因此包含由 $H$ 生成的理想。

</div>

## 第三十二章

<div data-mb-solution="ch32-ex01-answer" data-mb-for="ch32-ex01">

唯一顶点权重必须为一，邻接方程是 $d=e^\beta$，即 $\beta=\log d$。长度 $n$ 的路径投影等于同一路径配对，按 (32.2) 取值 $e^{-n\log d}=d^{-n}$；不同的两条等长路径给非对角项，取值零。这与该层共 $d^n$ 条路径且总投影为一相容。

</div>

<div data-mb-solution="ch32-ex02-answer" data-mb-for="ch32-ex02">

写 $\rho=(1+\sqrt5)/2$，则第一、第二顶点权重为 $m_1=\rho/(\rho+1)$ 与 $m_2=1/(\rho+1)$。二步路径回到第一顶点，所以它的权为 $\rho^{-2}m_1=1/(\rho(\rho+1))$。第一顶点发出的两条边分别终止于第一、第二顶点，它们的权为 $\rho^{-1}m_1$ 与 $\rho^{-1}m_2$，总和 $\rho^{-1}(m_1+m_2)=\rho^{-1}$。利用 $\rho^2=\rho+1$ 知这恰等于 $m_1$，与顶点关系相符。

</div>

<div data-mb-solution="ch32-ex03-answer" data-mb-for="ch32-ex03">

记权为 $(x,y)$、$\lambda=e^\beta$。方程是 $2x+y=\lambda x$、$2y=\lambda y$。若 $y>0$，第二式给 $\lambda=2$，第一式就逼 $y=0$，矛盾。故 $y=0$、$x=1$，第一式仍给 $\lambda=2$。在 $\beta=\log 2$ 有唯一规范 KMS 态，其零顶点集为第二顶点，零理想是由这个顶点投影生成的理想。删去第二顶点和两者之间的边后留下第一顶点的两个环，商是 $\mathcal O_2$；正权证书表明该态在此商忠实。

</div>

<div data-mb-solution="ch32-ex04-answer" data-mb-for="ch32-ex04">

邻接矩阵是 $\operatorname{diag}(d_1,d_2)$。若 $d_1\ne d_2$，非负归一特征向量只有 $(1,0)$、$(0,1)$，分别在逆温 $\log d_1,\log d_2$ 给唯一的规范 KMS 态；零顶点集分别是另一个顶点。若 $d_1=d_2=d$，唯一逆温为 $\log d$，权可以为任意 $(p,1-p)$（$0\le p\le1$）。因此态族是一条线段：内部两权都正，零顶点集为空；两个端点分别杀掉一个顶点。不会两权同时为零，因为态必须归一。

</div>

<div data-mb-solution="ch32-ex05-answer" data-mb-for="ch32-ex05">

在交换代数上任意态都是迹，故当 $\beta=0$ 时圆周一点的取值态满足 KMS 条件。取 $1$ 点为例，$\phi(u)=1$，但 $\phi(\gamma_{-1}(u))=-1$，所以它不规范不变。若态规范不变，每个非零整数 $n$ 的 $u^n$ 都在旋转下乘一个可以不是一的系数，故期望必须为零；单位的期望为一。三角多项式稠密，恰由这些矩确定态，而 Haar 积分满足它们。因而规范不变者恰为 Haar 态，取值态是省去该假设后额外出现的例子。

</div>


## 第三十三章

<div data-mb-solution="ch33-ex01-answer" data-mb-for="ch33-ex01">

取 $\lambda=a^D b$。若长度 $d\le D$ 的闭路 $c$ 在前 $d$ 位含 $b$，则 $c\lambda$ 已在那一位与 $\lambda$ 不同。否则 $c=a^d$，此时 $c\lambda=a^{D+d}b$ 的第 $D+1$ 位是 $a$，而 $\lambda$ 的这一位是 $b$。所以无论 $c$ 怎样选，$\lambda$ 都不是 $c\lambda$ 的前缀。

</div>

<div data-mb-solution="ch33-ex02-answer" data-mb-for="ch33-ex02">

从 $w$ 出发只能走 $ccc\cdots$，从 $v$ 出发则只能走 $xccc\cdots$。这两条路径都存在，故两个顶点投影分别是非零的一维投影。无限路径表示中的 $S_c$ 只作用在第一条路径上，且前添 $c$ 后还是同一条路径，所以 $S_c=p_w$ 在这个表示中成立。在原代数中，$S_c$ 受规范作用乘 $z$，而非零的 $p_w$ 保持不变，二者不能相等。于是 $S_c-p_w$ 是一个被表示杀掉的非零元。

</div>

<div data-mb-solution="ch33-ex03-answer" data-mb-for="ch33-ex03">

右边先压，$S_{aa}S_a^*Q=S_{aab}S_{ab}^*$。左压需要 $ab$ 和 $aab$ 前缀相容，但第二个字母分别为 $b,a$，所以 $QS_{aa}S_a^*Q=0$。另一方面 $S_aS_a^*$ 是以 $a$ 开头的路径投影，$Q$ 对应以 $ab$ 开头的更小投影，故 $QS_aS_a^*Q=Q$。后者是等长块留下的对角矩阵单位。

</div>

<div data-mb-solution="ch33-ex04-answer" data-mb-for="ch33-ex04">

没有边从 $w$ 回到 $v$，所以任何简单圈只能是 $w$ 的两个自环之一；每个环都以另一个环为出口，因此满足 (L)。两个顶点都有无限路径：从 $w$ 在环中继续，从 $v$ 先沿 $x$ 到 $w$ 再继续，故无限路径表示保留两个顶点投影。由定理 33.3 即知表示忠实。这一结论不需要检查其像是否带一个合适的圆周作用。

</div>

<div data-mb-solution="ch33-ex05-answer" data-mb-for="ch33-ex05">

从 $v$ 出发，可永远走 $a$，或先走 $j$ 次 $a$（$j\ge0$），然后走 $b$ 再永远走 $c$。因此全体是 $a^\infty$ 和 $a^jbc^\infty$。后一类的前缀 $a^jb$ 已经唯一规定后续，故都是开单点；前者不是开单点，因为任意长的 $a$ 前缀以后仍可离开。它们全都终究周期，虽有无穷多条却没有引理所需的路径。这里 $w$ 的圈无出口，恰好允许终究周期路径成为开单点，破坏了 Baire 论证的前提。

</div>

## 第三十四章

<div data-mb-solution="ch34-ex01-answer" data-mb-for="ch34-ex01">

两个自环都在唯一终端分量 $\{w\}$，并互为出口。由两项判据知共尾与 (L) 均成立。由 $v$ 的唯一出边关系，$S_eS_e^*=p_v$，而 $S_e^*S_e=p_w$。所以 $p_v,p_w,S_e,S_e^*$ 分别作 $e_{11},e_{22},e_{12},e_{21}$，给一组和为单位的二阶矩阵单位。以 $e_{i2}a_{ij}e_{2j}$ 拼装，得到 $C^*(E)\cong M_2(p_wC^*(E)p_w)$，逆识别由取各角 $e_{2i}(\cdot)e_{j2}$ 给出。在 $w$ 起始的路径只能走两个环，因此这个角由两个自环生成，满足以 $p_w$ 为单位的 Cuntz 关系；保留顶点并与规范作用相容，故它同构于 $\mathcal O_2$。整图代数于是是 $M_2(\mathcal O_2)$。

</div>

<div data-mb-solution="ch34-ex02-answer" data-mb-for="ch34-ex02">

此时 $v$ 的自环以通向 $w$ 的边为出口，$w$ 的两环仍互为出口，所以 (L) 没有失效。失效的是共尾：$w$ 无法回到 $v$ 自环给出的那条无限路径。集合 $\{w\}$ 遗传，且饱和，因为 $v$ 有一条自环通向集合外。删去 $\{w\}$ 后留下 $v$ 的单环，所以存在非零真理想且其商是 $C(\mathbb T)$。

</div>

<div data-mb-solution="ch34-ex03-answer" data-mb-for="ch34-ex03">

从 $w$ 返回 $w$ 的两条所求路径可取 $c$ 与 $ba$；首边 $c,b$ 不同。$S_c,S_{ba}$ 的初始投影都是 $p_w$，值域正交且不超过 $p_w$。由于 $a$ 是 $v$ 的唯一出边，$S_a S_a^*=p_v$ 且 $S_a^*S_a=p_w$。因此 $T_1=S_a S_c S_a^*$、$T_2=S_a S_{ba}S_a^*$ 都以 $p_v$ 为初始投影，且其值域是原来两值域经 $S_a$ 共轭的投影，仍正交并落在 $p_v$ 下。这样得到两个与 $p_v$ 等价的正交子投影。

</div>

<div data-mb-solution="ch34-ex04-answer" data-mb-for="ch34-ex04">

每个顶点都在同一个强连通的圈上，可达任何给定无限路径上的顶点，故共尾。沿圈每个顶点只有指定的一条出边，没有出口，所以不满足 (L)。利用例 29.3，代数为 $M_m(C(\mathbb T))$。矩阵值函数在 $1$ 处取值的核是非零真理想；每个顶点在该识别下是常数对角矩阵单位，取值后不为零，故没有杀掉任何顶点投影。

</div>

<div data-mb-solution="ch34-ex05-answer" data-mb-for="ch34-ex05">

在 $qAq$ 的谱中，$qaq$ 的最小值至少为 $\varepsilon$，故逆平方根存在，且 $(qaq)^{-1}\le\varepsilon^{-1}q$。对 $x=a^{1/2}q(qaq)^{-1/2}$ 计算
$$
 x^*x=(qaq)^{-1/2}qaq(qaq)^{-1/2}=q.
$$
于是 $xx^*$ 是投影，与 $q$ 经 $x$ 等价；又
$$
 xx^*=a^{1/2}q(qaq)^{-1}q a^{1/2}
 \le\varepsilon^{-1} a^{1/2}q a^{1/2}
 \le\varepsilon^{-1}a.
$$
因此只要遗传子代数含 $a$，它也含正元 $xx^*$，即使 $q$ 本身不在那里。这把在外部矩阵块找到的投影类型，搬到了指定的遗传子代数里。

</div>

## 第三十五章

<div data-mb-solution="ch35-ex01-answer" data-mb-for="ch35-ex01">

**35.1** 这里 $12=3r$，故重数 $r=4$；按矩阵单位的酉同构，可把包含写为 $M_3\otimes I_4\subset M_3\otimes M_4$。迹内积下 $L^2(M_4,\tau_4)$ 的维数为 $16$，定理 35.1 得
$$
 M_1\cong M_3\otimes M_{16}\cong M_{48},\qquad
 \tau_1(e_N)=1/16 .
$$
也可直接看秩：在 $M_3\otimes M_{16}$ 的标准矩阵表示里，$e_N=I_3\otimes P$ 的秩为 $3$，归一化迹为 $3/48=1/16$。迹指数是 $16$。

</div>

<div data-mb-solution="ch35-ex02-answer" data-mb-for="ch35-ex02">

**35.2** 取任意输入 $z$，将 $e_Nz$ 写作 $S\otimes I_r$。中间左乘得到 $AS\otimes E_{12}$ 或 $AS\otimes E_{11}$；末次投影只取第二项的归一化迹。因为 $\tau_r(E_{12})=0$ 且 $\tau_r(E_{11})=1/r$，
$$
 e_N L_{A\otimes E_{12}}e_N=0,\qquad
 e_N L_{A\otimes E_{11}}e_N=\frac{1}{r}\,L_{A\otimes I_r}e_N .
$$
两个矩阵单位在通常空间中同为秩一，却只有对角的那个留得下；由 (35.2) 也可立即看出这种区别来自迹而非秩。

</div>

<div data-mb-solution="ch35-ex03-answer" data-mb-for="ch35-ex03">

**35.3** $f_{21}=f_{12}^*$。公式 (35.5) 给 $T(z)=f_{12}\langle f_{12},z\rangle$，且 $\langle f_{12},f_{12}\rangle=\tau_2(2E_{22})=1$。故 $T$ 是到一维空间 $\mathbb C f_{12}$ 的正交投影，核是它在 $L^2(M_2,\tau_2)$ 中的正交补，例如由 $f_{11},f_{21},f_{22}$ 张成。归一化迹是在四维矩阵代数上取，等于 $1/4$。

</div>

<div data-mb-solution="ch35-ex04-answer" data-mb-for="ch35-ex04">

**35.4** $X,Y,Z$ 都自伴，平方为 $I_2$，迹为零；两两乘积是第三个乘上 $\pm i$，仍然迹零。因此 $B_0=I_2,B_1=X,B_2=Y,B_3=Z$ 在 $\tau_2$ 内积下正交归一。四者恰与 $M_2$ 的维数相同，故任意末因子 $C$ 都可写作 $\sum_jB_j\tau_2(B_j^*C)$。对简单张量应用此式再线性延伸，令 $u_j=I_d\otimes B_j$ 得
$$
 \sum_{j=0}^3u_jE_N(u_j^*x)=x,\qquad
 \sum_{j=0}^3L_{u_j}e_N L_{u_j^*}=I_H.
$$
每个 $u_j$ 都酉，故 $\sum_j u_j u_j^*=4I_M$，等于矩阵单位形式的 $r^2 I_M$。两组基的各项不同，但都是末因子迹内积的单位分解。

</div>

<div data-mb-solution="ch35-ex05-answer" data-mb-for="ch35-ex05">

**35.5** 两个例子的 $r$ 都是 $3$，基本构造的迹指数皆为 $9$。正元比较的最佳常数分别为 $1/3$ 和 $1/6$，故相应 Pimsner–Popa 指数分别是 $3,6$。在第二例，选前两个第二因子基向量 $b_1,b_2$ 与第一因子的标准基 $a_1,a_2$，令
$$
 v=\frac{a_1\otimes b_1+a_2\otimes b_2}{\sqrt2}.
$$
交叉项的第二因子迹为零，两个对角项归一化后各给 $a_j a_j^*/6$；因此 $E_N(vv^*)=I_M/6$。在向量 $v$ 上检验 $E_N(vv^*)-cvv^*$ 的二次型为 $1/6-c$，故任一 $c>1/6$ 都失败。

</div>

## 第三十六章

<div data-mb-solution="ch36-ex01-answer" data-mb-for="ch36-ex01">

**36.1** 在所给顺序下，$\Omega$ 的列坐标为 $2^{-1/2}(1,0,0,1)^\mathsf T$，故
$$
 P=\frac12
 \begin{pmatrix}
  1&0&0&1\\
  0&0&0&0\\
  0&0&0&0\\
  1&0&0&1
 \end{pmatrix}.
$$
对 $\Omega\otimes\eta_2$ 展开前两因子的两个项，第一项的末两因子为 $\eta_1\otimes\eta_2$，被投成零；第二项的末两因子为 $\eta_2\otimes\eta_2$，被投成 $\Omega/\sqrt2$。第一因子的展开系数也是 $1/\sqrt2$，所以结果为 $\eta_2\otimes\Omega/2$。

</div>

<div data-mb-solution="ch36-ex02-answer" data-mb-for="ch36-ex02">

**36.2** 简记 $P_0=P_{12},Q_0=P_{23}$。$P_0Q_0$ 的像包含在 $\operatorname{ran}P_0$，而在这一像空间上，$P_0Q_0=P_0Q_0P_0=r^{-2}I$。因此以 $\operatorname{ran}P_0$ 与其正交补分块，该乘积是对角块 $r^{-2}I$、$0$ 的上块三角矩阵。两块的维数分别是 $r$ 和 $r^3-r$，对 $r>1$ 都非零，故两特征值都出现，且无其他特征值。若两个投影交换，乘积也是正交投影，只可能有特征值 $0,1$，与 $0<r^{-2}<1$ 矛盾。

</div>

<div data-mb-solution="ch36-ex03-answer" data-mb-for="ch36-ex03">

**36.3** 逐次对只出现一次的末投影用 (36.5)：
$$
 \tau_3(e_0e_1e_2)=r^{-2}\tau_2(e_0e_1)
                 =r^{-4}\tau_1(e_0)=r^{-6}.
$$
另一词的两份 $e_2$ 中间夹着 $e_1$。由 (36.3)，$e_0e_2e_1e_2=r^{-2}e_0e_2$，然后
$$
 \tau_3(e_0e_2e_1e_2)=r^{-2}\tau_3(e_0e_2)
   =r^{-4}\tau_2(e_0)=r^{-6}.
$$
最后一步用了归一化迹在塔上的相容性。此处中间三项只贡献一次压缩标量并保留一个投影，不能当成彼此独立的三个末投影。

</div>

<div data-mb-solution="ch36-ex04-answer" data-mb-for="ch36-ex04">

**36.4** 不同对使用互不相交的因子，所以各投影两两交换。置换张量因子可把乘积写成 $m$ 个秩一投影与 $p-2m$ 个 $r$ 阶单位的张量积。其秩为
$$
 1^{m}r^{p-2m}=r^{p-2m},\qquad
 \tau=r^{-p}r^{p-2m}=r^{-2m}.
$$
这里的乘积本身仍为投影，和上一题的相邻乘积不同；后者一般既不对易也不是投影。

</div>

<div data-mb-solution="ch36-ex05-answer" data-mb-for="ch36-ex05">

**36.5** 令 $P_0=P_{12},Q_0=P_{23}$。若 $x$ 属于两者的像，则 $P_0Q_0P_0x=x$，但 (36.3) 又给 $r^{-2}x$，故 $x=0$。令 $B=(P_0-Q_0)^2=P_0+Q_0-P_0Q_0-Q_0P_0$，则
$$
 BP_0=P_0-P_0Q_0P_0=(1-r^{-2})P_0,\qquad
 BQ_0=(1-r^{-2})Q_0.
$$
所以 $B$ 在两像之和上是 $1-r^{-2}$ 乘单位，在其正交补上为零；此和的维数是 $2r$。由差算子自伴，其范数平方等于 $B$ 的范数，从而 $\|P_{12}-P_{23}\|=\sqrt{1-r^{-2}}$。

</div>

## 第三十七章

<div data-mb-solution="ch37-ex01-answer" data-mb-for="ch37-ex01">

**37.1 解。** 对角矩阵的谱是对角元组成的集合，因此 $\sigma(h)=\{-2,0,3\}$，$\|h\|=3$。$3I-h$ 的对角元为 $5,3,0$，范数为 $5>3$。对实变量分别代入 $t_+=\max(t,0)$、$t_-=\max(-t,0)$，得到 $h_+=\operatorname{diag}(0,0,3)$ 和 $h_-=\operatorname{diag}(2,0,0)$。它们的谱正平方根分别是 $\operatorname{diag}(0,0,\sqrt3)$ 和 $\operatorname{diag}(\sqrt2,0,0)$。正部与负部在不同对角坐标上非零，逐坐标相乘为零。

</div>

<div data-mb-solution="ch37-ex02-answer" data-mb-for="ch37-ex02">

**37.2 解。** 右移是等距算子，所以 $S^*S=I$，谱为 $\{1\}$。其像是由 $e_1,e_2,\ldots$ 张成的闭子空间，$P=SS^*$ 是到此像的正交投影。$Pe_0=0$、$Pe_1=e_1$，故 $0,1$ 都是特征值。若 $\lambda\ne0,1$，则
$$
(P-\lambda I)^{-1}=\frac{1}{1-\lambda}P-\frac1\lambda(I-P).
$$
用 $P^2=P$、$P(I-P)=0$ 乘回去便得到 $I$，故 $\sigma(P)=\{0,1\}$。式 (37.3) 比较 $1-xy$ 与 $1-yx$ 的可逆性，推广到 $\lambda I-xy$ 时须除以 $\lambda$。这个例子中 $SS^*$ 有非零核而 $S^*S$ 可逆，零点确实不能一起比较。

</div>

<div data-mb-solution="ch37-ex03-answer" data-mb-for="ch37-ex03">

**37.3 解。** $\lambda(I)=2-1=1$。因为 $|a_{jj}|=|\langle e_j,ae_j\rangle|\le\|a\|$，所以 $|\lambda(a)|\le3\|a\|$。取 $a=\operatorname{diag}(1,-1)$，范数为一而读数为三，故 $\|\lambda\|=3$。正投影 $\operatorname{diag}(0,1)$ 的读数是 $-1$。单位的读数虽为一，泛函范数也须为一才能通过命题 37.5 的检验。

</div>

<div data-mb-solution="ch37-ex04-answer" data-mb-for="ch37-ex04">

**37.4 解。** 若 $a-z1$ 在 $\mathcal A$ 中有逆 $b$，将左右两个逆等式施以 $T$，得到 $T(b)$ 是 $T(a)-z1$ 在 $\mathcal B$ 中的逆。因此 $\sigma_{\mathcal B}(T(a))\subseteq\sigma_{\mathcal A}(a)$。对自伴元 $a^*a$ 应用该包含，注意 $T(a^*a)=T(a)^*T(a)$，再用两边的范数恒等式与引理 37.2，得到
$$
\|T(a)\|^2=r_{\mathcal B}(T(a)^*T(a))\le r_{\mathcal A}(a^*a)=\|a\|^2 .
$$
证明只用 $T$ 保留代数运算与星运算，有界性由这个不等式得到。

</div>

<div data-mb-solution="ch37-ex05-answer" data-mb-for="ch37-ex05">

**37.5 解。** $c_0$ 在一致极限下封闭，也在乘以任意有界序列及取点态共轭后保持，故商的乘法和星运算良定义。商完备可由以下构造看出。对商中的 Cauchy 列选一个子列，使第 $j$ 个相邻差的商范数小于 $2^{-j}$，并为该差选范数小于 $2^{1-j}$ 的代表。从子列首项的一份代表起步，在 $\ell^\infty$ 中逐项加上这些差的代表。该级数收敛，且每个部分和的商类就是子列的相应项。因此级数和的商类是子列的极限，也是原 Cauchy 列的极限。

对 $y\in c_0$，有 $\limsup|x_n-y_n|=\limsup|x_n|$，故商范数至少为该上极限。反过来，取 $y$ 为 $x$ 的前 $N$ 项截断，则 $\|x-y\|_\infty=\sup_{n>N}|x_n|$，令 $N$ 趋于无穷得反向不等式。上极限公式给次乘性，且 $\|[x]^*[x]\|=\limsup|x_n|^2=\|[x]\|^2$，所以 $\mathcal A$ 是含幺 $C^*$ 代数。

$a=a^*$ 且 $a^2=1$。当 $\lambda\ne\pm1$ 时，$(a-\lambda1)^{-1}=(a+\lambda1)/(1-\lambda^2)$。而 $a-1$ 和 $a+1$ 都代表不趋于零的序列，且乘积为零，因此两者都不可逆，$\sigma_{\mathcal A}(a)=\{-1,1\}$。对 $C^*(1,a)$ 用 (37.2) 的函数表述，在两个谱点分别取值。依命题 37.5 证明中的等范延拓与单位上的范数检验，各自延拓为 $\mathcal A$ 的态，仍在 $a$ 上读出所选谱点。

</div>

<div data-mb-solution="ch37-ex06-answer" data-mb-for="ch37-ex06">

**37.6 解。** 若 $c_0$ 中有乘法单位，对每个单位坐标序列 $e_n$ 相乘都应保持 $e_n$，故单位的每个坐标为一，而常数一序列不趋于零。对 $x\in c_0$，算子作用给 $(L_a+\lambda I_{\mathcal A})x=((a_n+\lambda)x_n)_n$，所以其范数至多为 $\sup_n|a_n+\lambda|$。每个 $e_n$ 都是范数为一的输入，在它上面输出的范数恰是 $|a_n+\lambda|$，故上界就是算子范数。

将算子送到序列 $(a_n+\lambda)_n$，得到乘法、单位与共轭的逐点对应，并且刚才的范数等式保证等距。所得序列的极限就是 $\lambda$。反过来，收敛序列减去其极限便是一个趋零序列，所以每个收敛序列都由单位化中的唯一元素得到。

</div>
