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
