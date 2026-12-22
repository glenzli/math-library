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
