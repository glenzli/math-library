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

## 第三十八章

<div data-mb-solution="ch38-ex01-answer" data-mb-for="ch38-ex01">

**38.1 解。** 标量时 $s_F=2x^2$、$e_{F,\delta}=2x^2/(2x^2+\delta)$，误差是 $\delta x/(2x^2+\delta)$。对 $x>0$，不等式 $2x^2+\delta\ge2\sqrt{2\delta}\,x$ 给出上界 $\sqrt\delta/(2\sqrt2)$，等号在 $x=\sqrt{\delta/2}$ 取得；$x=0$ 时误差为零。矩阵中取 $x=\sqrt\delta E_{12}$，则 $x^*x=\delta E_{22}$、$xx^*=\delta E_{11}$，所以 $s_F=\delta I$、$e_{F,\delta}=I/2$。左右误差都为 $\|x\|/2=\sqrt\delta/2$。因此一般估计的常数不能用标量最大值来替代。

</div>

<div data-mb-solution="ch38-ex02-answer" data-mb-for="ch38-ex02">

**38.2 解。** 令 $e_F=\mathbf1_F$，$F$ 为任意有限子集。这些函数是正收缩。给定 $x\in c_0(S)$ 及 $\varepsilon>0$，令 $F_0=\{s:|x_s|\ge\varepsilon\}$。当 $F\supseteq F_0$ 时，$\|x-e_Fx\|=\sup_{s\notin F}|x_s|\le\varepsilon$。代数交换，右乘有同一个估计。

对每个 $x\in c_0(S)$，其非零坐标集合为 $\bigcup_{m\ge1}\{s:|x_s|\ge1/m\}$，因此至多可数。若 $(u_n)$ 是任何由 $c_0(S)$ 元素组成的序列，则所有 $u_n$ 的非零坐标并在一起仍至多可数。取未被包含的 $s_0$，则 $\mathbf1_{\{s_0\}}u_n=0$ 对每个 $n$ 都成立，不可能以范数收敛到 $\mathbf1_{\{s_0\}}$。故没有逼近单位序列，即使去掉正性、收缩性也不行。

</div>

<div data-mb-solution="ch38-ex03-answer" data-mb-for="ch38-ex03">

**38.3 解。** 若 $b=0$，取零代表。若 $b\ne0$，任取代表 $x$，取自伴部分 $h=(x+x^*)/2$，则 $q(h)=(b+b^*)/2=b$。令 $M=\|b\|$，在实轴上取 $f(t)=\max(0,\min(t,M))$，置 $a=f(h)$。函数 $f$ 非负、值不超过 $M$，且 $f(0)=0$，故 $a$ 是原代数中的正元且 $\|a\|\le M\le1$。在包含 $0$、$h$ 与 $b$ 两边谱的闭区间，用无常数项的多项式一致逼近 $f$。商映射在多项式上和代入交换，且由商范数定义连续，所以 $q(a)=f(q(h))=f(b)=b$，末步用了 $\sigma(b)\subseteq[0,M]$。由 $\|q(a)\|\le\|a\|$ 还得到 $\|a\|=M$。整个过程起于任意代表，最后才得到最优范数。

</div>

<div data-mb-solution="ch38-ex04-answer" data-mb-for="ch38-ex04">

**38.4 解。** 对秩一算子 $\theta_{u,v}\xi=u\langle v,\xi\rangle$，有 $p_n\theta_{u,v}=\theta_{p_nu,v}$、$\theta_{u,v}p_n=\theta_{u,p_nv}$；这是因为 $p_n=p_n^*$。由 $\|\theta_{u,v}\|\le\|u\|\|v\|$，且 $p_nu\to u$、$p_nv\to v$，得到两侧的范数收敛。有限秩算子是有限个秩一算子之和，在紧算子中范数稠密；投影是收缩，故相同极限推广到每个紧算子。

$\pi(p_n)$ 强收敛到 $P=I_H\oplus0$，因为对每个 $(u,z)$，差向量为 $((p_n-I_H)u,0)$，其范数趋零。$\|\pi(p_n)-P\|\le1$，而在 $(e_{n+1},0)$ 上差向量范数为 $1$，所以距离恰为 $1$。该表示在第二个直和分量上恒为零，因而强极限不是整个 $H\oplus\mathbb C$ 的单位。

</div>

<div data-mb-solution="ch38-ex05-answer" data-mb-for="ch38-ex05">

**38.5 解。** 以 $I=\mathcal K(H)$ 用 (38.2)，得
$$
\|q(D)\|=\lim_{m\to\infty}\|D(I_H-p_m)\|
        =\lim_{m\to\infty}\sup_{n>m}|a_n|=\limsup_{n\to\infty}|a_n|.
$$
对角算子的范数上界由平方和逐坐标估计，下界用单个标准基向量。因此 $q(D)=0$ 当且仅当 $a_n\to0$；此时也可直接用 $Dp_m$ 在范数下逼近 $D$。当 $a_n=(-1)^n$ 时，$D^2=I_H$，从而 $q(D)^2=q(I_H)$，其逆就是自身；尾部上确界始终为一，所以范数是 $1$。

</div>

## 第三十九章

<div data-mb-solution="ch39-ex01-answer" data-mb-for="ch39-ex01">

**39.1 解。** 记 $p=\operatorname{diag}(1,0,1)$。$hbh$ 的第二行、第二列都是零；反过来，若 $a=pap$，令 $g=\operatorname{diag}(1/2,0,1)$，则 $h(gag)h=pap=a$。因此 $\operatorname{Her}(h)$ 的全部矩阵为
$$
\begin{pmatrix}
a_{11}&0&a_{13}\\
0&0&0\\
a_{31}&0&a_{33}
\end{pmatrix},\qquad a_{ij}\in\mathbb C.
$$
单位是 $p$，$E_{12}$ 不在其中。若 $a\ge0$ 且 $a=pap$，则对每个向量 $v$，$v^*av=(pv)^*a(pv)\le\|a\|\|pv\|^2$，故 $a\le\|a\|p$。又 $h-p=\operatorname{diag}(1,0,0)\ge0$，得到 $a\le\|a\|h$。

</div>

<div data-mb-solution="ch39-ex02-answer" data-mb-for="ch39-ex02">

**39.2 解。** 若 $1\in\mathcal D$ 且 $\mathcal D$ 遗传，定理 39.2 给任意 $a\in\mathcal A$ 都满足 $a=1a1\in\mathcal D$。也可先对缩放到单位区间的正元使用遗传性，再由正元线性生成全代数。在对角子代数中有单位 $I$，而 $P=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$ 是到 $(1,1)$ 所张成直线的正交投影，满足 $0\le P\le I$，不属于对角子代数。

</div>

<div data-mb-solution="ch39-ex03-answer" data-mb-for="ch39-ex03">

**39.3 解。** 每个 $h a h$ 在零点消失，所以该遗传子代数只含零处消失的函数。反过来，对这样的 $f$，$r_\varepsilon(t)=t/(t+\varepsilon)$。给定 $\eta>0$，由连续性取 $d>0$，使 $0\le t<d$ 时 $|f(t)|<\eta$。在这段上 $|(1-r_\varepsilon(t)^2)f(t)|\le\eta$。在 $t\ge d$ 上，
$$
|1-r_\varepsilon(t)^2|\le2(1-r_\varepsilon(t))
\le2\varepsilon/d.
$$
所以误差的上确界趋零，由 (39.2) 得 $f\in\operatorname{Her}(h)$。若它有单位 $u$，由 $u(t)t=t$ 得 $u(t)=1$ 对所有 $t>0$ 成立，与连续性及 $u(0)=0$ 矛盾。

对 $k(t)=t^2$ 同理：在 $[d,1]$ 上把 $d$ 换成下界 $d^2$，在 $[0,d)$ 仍由 $f$ 小而控制。故它们的遗传子代数相等。若 $t\le Ct^2$ 对所有 $t>0$ 成立，就有 $1/t\le C$，不可能对趋零的 $t$ 保持。因此遗传代数相等并不要求这种全局线性控制。

</div>

<div data-mb-solution="ch39-ex04-answer" data-mb-for="ch39-ex04">

**39.4 解。** 因 $k\in\operatorname{Her}(k)$ 且 $0\le h\le k$，遗传性给 $h\in\operatorname{Her}(k)$。用 (39.1) 的最小性即得所求包含。若 $\gamma>0$，两个连续函数 $t^\gamma,t^{1/\gamma}$ 都在零点取零。于是 $h^\gamma$ 属于含 $h$ 的遗传子代数，而 $h=(h^\gamma)^{1/\gamma}$ 属于含 $h^\gamma$ 的遗传子代数。分别使用最小性，得到相等。若把 $h^0$ 规定为单位，取 $\mathcal A=M_2(\mathbb C)$、$h=E_{11}$，则 $\operatorname{Her}(h)=\mathbb C E_{11}$，而 $\operatorname{Her}(h^0)=M_2(\mathbb C)$，两者不同。

</div>

<div data-mb-solution="ch39-ex05-answer" data-mb-for="ch39-ex05">

**39.5 解。** 有 $r_\varepsilon e_j=\frac{2^{-j}}{2^{-j}+\varepsilon}e_j$，所以
$$
\|I_H-r_\varepsilon\|=\sup_{j\ge1}\frac{\varepsilon}{2^{-j}+\varepsilon}=1.
$$
每个固定坐标的系数趋于一，故在有限支撑向量上收敛到恒等；$\|r_\varepsilon\|\le1$ 把该极限推广到每个向量。这与范数距离为一并不矛盾。由于 $r_\varepsilon^2$ 的对角元也在 $j\to\infty$ 时趋零，所以 $\|I_H-r_\varepsilon^2\|=1$，(39.2) 排除 $I_H\in\operatorname{Her}(h)$。对有限坐标投影，误差仅在前 $n$ 个坐标有值，且误差系数随 $j$ 增大，因此
$$
\|p_n-r_\varepsilon p_n r_\varepsilon\|
=1-\left(\frac{2^{-n}}{2^{-n}+\varepsilon}\right)^2.
$$
它对固定 $n$ 随 $\varepsilon\downarrow0$ 趋零，但不能在所有 $n$ 上一致趋零。

</div>

## 第四十章

<div data-mb-solution="ch40-ex01-answer" data-mb-for="ch40-ex01">

**40.1 解。** 若某 $s_j=0$，在第 $j$ 坐标取值而不看矩阵分量，得到在 $h$ 上取零的非零正泛函。若 $B$ 不可逆，取 $\ker B$ 中的单位向量，在矩阵分量上取相应向量态，同样反驳严格正性。若每个 $s_j>0$ 且 $B$ 可逆，则
$$
r_m=\left(\left(\frac{s_j}{s_j+m^{-1}}\right)_{j\ge1},\ B(B+m^{-1}I_2)^{-1}\right).
$$
矩阵分量在范数下趋于 $I_2$，因为 $B$ 的最小特征值严格大于零。序列分量逐坐标趋于 $1$，且一致不超过 $1$；乘以一个固定的趋零序列时，先把尾部的极小绝对值控制住，再在有限多个坐标上取极限，便得到两侧乘法的范数收敛。于是 $(r_m)$ 是全代数的逼近单位。命题 39.3 给每个 $r_m a r_m$ 在 $\operatorname{Her}(h)$ 中，它们又趋于 $a$，得到严格正性。由于 $s_j\to0$，这里即使每个 $s_j>0$，也有 $\inf_j s_j=0$。

</div>

<div data-mb-solution="ch40-ex02-answer" data-mb-for="ch40-ex02">

**40.2 解。** 对紧算子 $T$，单位球像的闭包是紧度量空间。对每个正整数 $m$ 取有限的 $1/m$ 网，把这些网并起来便得到可数稠密集。把单位球像按整数倍放大，可见整个像的闭包可分。假设有逼近单位序列 $(e_n)$，令 $K$ 是所有 $e_nH$ 的闭线性张成。把每个像的闭包的可数稠密集取并，再取有理复系数的有限线性组合，得到 $K$ 可分。$H$ 有不可数标准正交基，因此不可分，$K\ne H$。取 $K^\perp$ 中的单位向量 $\xi$，令 $p$ 是其秩一投影。对每个 $n$，有 $p e_n=0$，不可能收敛到 $p$。这排除了逼近单位序列。定理 40.2 随即排除严格正元。

</div>

<div data-mb-solution="ch40-ex03-answer" data-mb-for="ch40-ex03">

**40.3 解。** 若 $f\in C([0,1])$ 非零，则有一个在 $[0,1]$ 中相对开、Lebesgue 测度为正的集合 $U$，使 $|f|$ 在 $U$ 上有正下界。乘法算子在 $\mathbf1_U$ 上非零，所以表示忠实。常数函数 $1$ 的像是恒等算子，故表示非退化。若 $t g(t)=0$ 几乎处处，则 $g=0$ 几乎处处，因为单点 $\{0\}$ 为零测集。若常数函数 $1$ 属于 $\pi(h)$ 的像，则需要 $g(t)=1/t$ 几乎处处，但 $\int_0^1 t^{-2}\,dt=\infty$，故该向量不在 $L^2$，也就否定满射。取点态读数 $\varphi(f)=f(0)$，它正且在单位上取一，而 $\varphi(h)=0$，所以按定理 40.3，$h$ 不严格正。

</div>

<div data-mb-solution="ch40-ex04-answer" data-mb-for="ch40-ex04">

**40.4 解。** 令 $c=1-h(h+\varepsilon1)^{-1}$，在单位化中它是正收缩。$h$ 在单位化的标量商中像为零，而 $c$ 的像是 $1$；由命题 38.3 商映射的收缩性，$\|c\|\ge1$。这里标量商的单位在非零商中的范数为一，所以 $\|c\|=1$。第三十七章的单位化范数正是作为左乘算子作用在 $\mathcal A$ 上的范数，故 $\sup_{\|y\|\le1}\|cy\|=\|c\|=1$。伴随等距且 $c=c^*$，故 $\sup_{\|x\|\le1}\|xc\|=\sup_{\|y\|\le1}\|cy\|=1$，这就是所求。严格正性保证每个固定 $x$ 的误差随 $\varepsilon\downarrow0$ 消失，但这个单位球上确界对每个 $\varepsilon$ 都保持为一。

</div>

<div data-mb-solution="ch40-ex05-answer" data-mb-for="ch40-ex05">

**40.5 解。** 记 $M=\|\varphi\|$；$M=0$ 时结论直接成立。由正泛函半正定型的 Cauchy–Schwarz 不等式，
$$
|\varphi(e_\alpha x)|^2\le\varphi(e_\alpha^2)\varphi(x^*x)
\le\varphi(e_\alpha) M\|x\|^2.
$$
第二步用了 $0\le e_\alpha^2\le e_\alpha$。对 $\|x\|\le1$ 使用 $e_\alpha x\to x$，得到 $\liminf_\alpha\varphi(e_\alpha)\ge|\varphi(x)|^2/M$，再对这样的 $x$ 取上确界得 $\liminf\ge M$。因为 $\varphi(e_\alpha)\le M$，故极限为 $M$。

对 $x\in\mathcal A$、$\lambda\in\mathbb C$，有 $\varphi(x+\lambda e_\alpha)\to\varphi(x)+\lambda M$，并且
$$
\|x+\lambda e_\alpha\|
\le\|(x+\lambda1)e_\alpha\|+\|x-xe_\alpha\|
\le\|x+\lambda1\|+\|x-xe_\alpha\|.
$$
由 $\varphi$ 的范数界并取极限，得 $\|\widetilde\varphi\|\le M$。它延拓原泛函，故范数恰为 $M$，且 $\widetilde\varphi(1)=M$。命题 37.5 应用于 $\widetilde\varphi/M$，得延拓为正线性泛函。

</div>

## 第四十一章

<div data-mb-solution="ch41-ex01-answer" data-mb-for="ch41-ex01">

**41.1 解。** 设 $P_n$ 是单个坐标的投影。若 $T$ 是乘子，则 $TP_n$ 属于所表示的 $c_0$，所以它是对角算子；又 $TP_n$ 在其他坐标的输入上为零，故 $Te_n=t_ne_n$。因此 $T$ 对角，且 $|t_n|\le\|T\|$。反过来，任意有界序列 $(t_n)$ 的对角算子在左右乘一个趋零序列时，得到的对角序列依然趋零，是乘子。范数为 $\sup_n|t_n|$，用逐坐标平方和取上界、在单个坐标上测试取下界。乘子代数即 $\ell^\infty$，单位化只是全体收敛序列；例如 $((-1)^n)_n$ 在前者中不在后者中。

</div>

<div data-mb-solution="ch41-ex02-answer" data-mb-for="ch41-ex02">

**41.2 解。** 取 $a=E_{21}$、$b=I$。如果 $R(a)=pa$，则 $aL(b)=E_{21}p=E_{21}$，但 $R(a)b=pE_{21}=0$，违反相容性。任一可行的 $R$ 在相容式取 $b=I$ 后必须满足 $R(a)=aL(I)=ap$。反之，$L(a)=pa$、$R(a)=ap$ 确实满足三式，直接由结合律核对。对当前的 $a$，$L(a)=0$ 但 $R(a)=E_{21}$；因为 $p$ 不是中心元，左右作用不必相同。

</div>

<div data-mb-solution="ch41-ex03-answer" data-mb-for="ch41-ex03">

**41.3 解。** 理想条件保证 $ca,ac\in\mathcal A$，范数均不超过 $\|c\|\|a\|$，且由结合律满足 (41.2)。保持乘积、伴随由 (41.3) 逐项核对，$\mathcal C$ 的单位给乘子的单位。如果双中心化子为零，当然有 $c\mathcal A=0$。反过来，$c\mathcal A=0$ 表示左侧映射为零，按定理 41.2 的唯一性，其对应乘子为零，因此右侧映射也为零。题中 $\mathcal A$ 自身含单位 $(I_2,0)$，所以 $M(\mathcal A)=\mathcal A$。按 $M_2(\mathbb C)$ 识别，映射为 $(X,\lambda)\mapsto X$，核为 $0\oplus\mathbb C$。

</div>

<div data-mb-solution="ch41-ex04-answer" data-mb-for="ch41-ex04">

**41.4 解。** $Sp_nS^*$ 是到 $\operatorname{span}\{e_1,\ldots,e_n\}$ 的投影，即 $p_{n+1}-P_0$，其中 $P_0$ 投影到 $\mathbb C e_0$。$S^*p_nS$ 是到 $\operatorname{span}\{e_0,\ldots,e_{n-2}\}$ 的投影，即 $p_{n-1}$，并约定 $p_0=0$。因为 $\|S(p_n-I_H)\xi\|=\|(p_n-I_H)\xi\|\to0$ 对每个 $\xi$ 成立，所以 $Sp_n\to S$ 强收敛。但 $\|S(p_n-I_H)\|=1$，可在 $e_n$ 上取到，故不是范数收敛。

在 $M(\mathcal K(H))=\mathcal B(H)$ 中，$S^*S=I_H$，其双中心化子是 $(a\mapsto a,\ a\mapsto a)$。$SS^*=I_H-P_0$，双中心化子是 $(a\mapsto a-P_0a,\ a\mapsto a-aP_0)$。这两个相减项未必相等：例如取把 $e_1$ 送到 $e_0$、其他坐标送到零的矩阵单位，则 $P_0a=a$ 而 $aP_0=0$。

</div>

<div data-mb-solution="ch41-ex05-answer" data-mb-for="ch41-ex05">

**41.5 解。** 对任何乘子 $T\in\mathcal B(H)$，有 $\rho(Tp_n)=(Tp_n)\oplus0$，在 $H\oplus\mathbb C$ 上强收敛到 $T\oplus0$，这给出 (41.4) 的具体值。它在第二分量上不是含幺的。假设有一个含幺星同态 $\Phi$ 延拓 $\rho$。因为 $Tp_n,p_nT$ 紧，乘法规则给
$$
\Phi(T)(p_n\oplus0)=(Tp_n)\oplus0,\qquad
(p_n\oplus0)\Phi(T)=(p_nT)\oplus0.
$$
对固定 $\Phi(T)$ 分别取强极限，不必使用 $\Phi$ 的任何强连续性，得 $\Phi(T)(I_H\oplus0)=(I_H\oplus0)\Phi(T)=T\oplus0$。故两个分量都保持不变，$\mathbb C$ 分量给一个含幺的星同态 $\chi:\mathcal B(H)\to\mathbb C$。由 $U_j^*U_j=I_H$ 可知 $|\chi(U_j)|=1$ 对 $j=0,1$ 都成立，但 $U_0^*U_1=0$ 又给 $\overline{\chi(U_0)}\chi(U_1)=0$，矛盾。因此所假设的含幺延拓不存在。

</div>

## 第四十二章

<div data-mb-solution="ch42-ex01-answer" data-mb-for="ch42-ex01">

**42.1 解。** $h$ 与 $p_n$ 都是对角算子，所以两侧乘法得到相同的对角尾部，范数为 $\sup_{j>n}2^{-j}=2^{-(n+1)}$。因此 $p_h(I_H-p_n)=2^{-n}$。而 $I_H-p_n$ 是非零正交投影，测试 $e_{n+1}$ 得范数为 $1$。所求的严格极限要求对每个紧测试算子都成立，而不是只测 $h$；直接的全称验证来自第三十八章练习 38.4 中有限秩近似的证明。

</div>

<div data-mb-solution="ch42-ex02-answer" data-mb-for="ch42-ex02">

**42.2 解。** 若严格收敛，以单坐标指示序列测试，就得到该坐标上的收敛。反过来，设 $(t_\alpha)_\alpha$ 一致有界且逐坐标趋于 $t$。有某个常数 $C$ 满足 $\|t_\alpha-t\|_\infty\le C$。对给定 $a\in c_0$，若 $C=0$ 无需估计；否则先选有限坐标集，使外部的 $|a_j|$ 不超过 $\eta/(2C)$。外部的乘积绝对值至多 $\eta/2$，有限坐标集上由逐坐标收敛选一个共同靠后的网指标，也把乘积压低到 $\eta/2$。因为 $\eta>0$ 任意，所以 $\|(t_\alpha-t)a\|_\infty\to0$；交换性给另一侧。对无界反例令 $t_n=n\mathbf1_{\{n\}}$，它逐坐标趋零；但若 $a_j=1/j$，则 $\|t_n a\|_\infty=1$。故不严格趋零。

</div>

<div data-mb-solution="ch42-ex03-answer" data-mb-for="ch42-ex03">

**42.3 解。** 乘法算子是自伴的，只需证明强收敛一次。对 $g\in L^2([0,1])$，
$$
\|f_n g\|_2^2=\int_0^1 (1-t)^{2n}|g(t)|^2\,dt\longrightarrow0,
$$
因为被积函数对几乎所有 $t$ 趋零，且被可积函数 $|g|^2$ 支配。另一方面，在含幺代数 $C([0,1])$ 中以 $1$ 测试，$p_1(f_n)=2\|f_n\|_\infty=2$，所以没有严格收敛到零。这与练习 40.3 一样利用了同一个现象：几乎处处的向量读数可以忽略端点，而代数范数仍测试端点。

</div>

<div data-mb-solution="ch42-ex04-answer" data-mb-for="ch42-ex04">

**42.4 解。** 若 $\xi=\sum_{j\ge0}\xi_j e_j$，则 $\|(S^*)^n\xi\|^2=\sum_{j\ge n}|\xi_j|^2\to0$，所以强收敛到零。令 $P_0$ 投影到 $\mathbb C e_0$。对 $n\ge1$，$(S^*)^nP_0=0$，但 $P_0(S^*)^n$ 将 $e_n$ 送到 $e_0$，且算子范数为 $1$。故左侧测试失败。同时伴随 $S^n$ 在固定单位向量 $e_0$ 上的像一直有范数 $1$，它不强趋零。

</div>

<div data-mb-solution="ch42-ex05-answer" data-mb-for="ch42-ex05">

**42.5 解。** 命题 42.2 给严格极限 $T$，且 $\|T\|\le1$。取第四十一章的忠实非退化实现，由命题 42.4，$T_\alpha\to T$ 强星收敛。因此对每个 $\xi\in H$，
$$
\langle\xi,T\xi\rangle=\lim_\alpha\langle\xi,T_\alpha\xi\rangle\ge0.
$$
极化说明 $T$ 自伴，算子正性的二次型判据给 $T$ 为正；在具体 $C^*$ 子代数中，正平方根由本代数内的连续函数演算获得。于是 $T$ 是乘子代数中的正收缩。

反方向取 $H=\ell^2(\mathbb N)$、$\mathcal A=\mathcal K(H)$，写 $P_n$ 为到 $\mathbb C e_n$ 的投影。$T_n=I_H-2P_n$ 自伴且范数为一，但在 $e_n$ 上的二次型为 $-1$，所以各项不正。由 $\|P_n\xi\|=|\langle e_n,\xi\rangle|\to0$，它们强星趋于 $I_H$，由命题 42.4 严格趋于 $I_H$，而后者是正收缩。

</div>

## 第四十三章

<div data-mb-solution="ch43-ex01-answer" data-mb-for="ch43-ex01">

**43.1 解。** 由练习 41.1，$M(c_0)=\ell^\infty$，且 $j(x)$ 就是同一个序列 $x$ 作为逐坐标乘子。标量 $\lambda$ 可以用常数序列 $\lambda1$ 提升，所以 $\tau(\lambda)=\lambda p(1)$。拉回的有序对恰为 $(m,\lambda)$，其中 $m-\lambda1\in c_0$，也就是 $\lim_n m_n=\lambda$。常数序列 $1$ 不趋零，所以 $p(1)\ne0$，$\tau$ 单射；命题 43.3 给本质性。$\lambda\mapsto\lambda1$ 是取值于 $c$ 的星同态截面，故扩张分裂。本质与分裂并不互相排斥。

</div>

<div data-mb-solution="ch43-ex02-answer" data-mb-for="ch43-ex02">

**43.2 解。** 在分量运算中，$(i,b)$ 对 $\mathcal I\oplus0$ 的左右乘法分别由 $i$ 的左乘与右乘给出，所以 $j(i,b)=i$，这里用原理想在乘子中的嵌入。故 $p(j(i,b))=0$，给 $\tau=0$。若 $i$ 左乘整个 $\mathcal I$ 为零，则取右因子 $i^*$ 即得 $\|i\|^2=0$；因而消灭子恰为 $0\oplus\mathcal B$，与理想交零而在商上像为整个 $\mathcal B=\ker\tau$。截面是 $b\mapsto(0,b)$，直接保持运算。

</div>

<div data-mb-solution="ch43-ex03-answer" data-mb-for="ch43-ex03">

**43.3 解。** $u$ 和 $1-u$ 是正交投影，并且各自都不趋零，所以它们的像是非零正交投影，和为 $p(1)$。这给 $\tau$ 的星同态性质。若 $a p(u)+b p(1-u)=0$，分别乘这两个投影得 $a p(u)=0$、$b p(1-u)=0$，故 $a=b=0$，得到单射。

拉回由 $m-\lambda u-\mu(1-u)\in c_0$ 的 $(m,(\lambda,\mu))$ 构成，即偶数子序列趋 $\lambda$、奇数子序列趋 $\mu$ 的有界序列；奇偶极限唯一决定商坐标。其商范数为 $\max(|\lambda|,|\mu|)$，因为用尾部上极限公式计算 $m+c_0$ 的范数，恰得到两个子序列极限绝对值的较大者。映射 $(\lambda,\mu)\mapsto\lambda u+\mu(1-u)$ 保持乘法和伴随，并且通过 $p$ 给出 $\tau$；由命题 43.3，扩张分裂。

</div>

<div data-mb-solution="ch43-ex04-answer" data-mb-for="ch43-ex04">

**43.4 解。** 当 $k\ge0$ 时 Toeplitz 压缩 $T_{z^k}=S^k$；当 $k<0$ 时 $T_{z^k}=(S^*)^{-k}$，可逐个 Hardy 标准基向量验证。由于 $p(S^*)=p(S)^{-1}$，所以任意整数幂都给 $p(T_{z^k})=p(S)^k$。若 $p(V)=p(S)^k$，则 $V-T_{z^k}$ 紧。$T_{z^k}$ 的核与余核维数分别为 $\max(-k,0)$、$\max(k,0)$，所以它是 Fredholm，指数为 $-k$。第二十章的紧扰动不变性给 $V$ 同样 Fredholm 且同指数。酉算子指数为零，因此只有 $k=0$ 时可能有酉提升；此时取 $I_H$ 即可。

</div>

<div data-mb-solution="ch43-ex05-answer" data-mb-for="ch43-ex05">

**43.5 解。** 若 $\mathcal E_\tau$ 有单位 $(m,b)$，则第二投影满射，故 $b=1_\mathcal B$。这个单位作用在 $(i,0)$ 上须不改变它，因而 $mi=i=im$ 对每个 $i\in\mathcal I$ 成立。由第四十一章的本质性，$(m-1_{M(\mathcal I)})\mathcal I=0$ 推出 $m=1_{M(\mathcal I)}$。所以存在单位必要求 $\tau(1_\mathcal B)=p(1_{M(\mathcal I)})$。反过来，这个条件使分量单位组成的有序对属于拉回，而它在分量运算中乘任何元素都保持不变。

当 $\mathcal I=c_0$、$\mathcal B=\mathbb C$ 时，零映射的拉回是 $c_0\oplus\mathbb C$。因为 $p(1)\ne0$，条件失败，代数无单位。练习 43.1 的映射把 $1$ 送到 $p(1)$，拉回是收敛序列代数，单位是 $(1,1)$，第一分量表示常数序列。

</div>

## 第四十四章

<div data-mb-solution="ch44-ex01-answer" data-mb-for="ch44-ex01">

**44.1 解。** 令 $X=[a_{ij}]=Y^*Y$，把标量列 $u$ 看作列 $(u_i1)_i$。则 $u^*Xu=(Yu)^*(Yu)$，是 $\mathcal A$ 中若干形如 $b^*b$ 的元素之和，因而为正。由线性，
$$
u^*[\varphi(a_{ij})]u=\varphi(u^*Xu)\ge0.
$$
对每个 $n$ 都成立，故 $\varphi$ 完全正。取 $H=\mathbb C$ 时，$a\otimes z$ 送到 GNS 商中的 $z[a]$，其内积为 $\bar z w\varphi(a^*b)$，正与 (44.2) 相同。于是商空间完备化后得到酉同构，左乘表示相容，$V(1)$ 对应 GNS 循环向量 $[1]$。

</div>

<div data-mb-solution="ch44-ex02-answer" data-mb-for="ch44-ex02">

**44.2 解。** $V^*V=P_1+P_2=I_2$，并且 $V^*(a\oplus a)V=P_1aP_1+P_2aP_2$。取 $\xi=e_1$ 时，$\pi(a)V\xi=(ae_1,0)$ 随 $a$ 遍历第一份 $\mathbb C^2$；取 $\xi=e_2$ 时，得到第二份 $\mathbb C^2$。所以这是最小膨胀。若 $a=[a_{ij}]$，则
$$
\Phi(a^*a)-\Phi(a)^*\Phi(a)
=\operatorname{diag}(|a_{21}|^2,|a_{12}|^2).
$$
第一条等号就逼出 $a_{21}=a_{12}=0$。对角矩阵的两条等号都成立，因此乘法域正是对角子代数。

</div>

<div data-mb-solution="ch44-ex03-answer" data-mb-for="ch44-ex03">

**44.3 解。** 在 $K=\bigoplus_{j=1}^r\mathbb C^n$ 上取 $\pi(a)=\bigoplus_{j=1}^r a$，并令 $V1=(\sqrt{\lambda_j}u_j)_{j=1}^r$。则
$$
V^*\pi(a)V=\sum_{j=1}^r\lambda_j u_j^*a u_j=\operatorname{Tr}(Da).
$$
对任意 $(v_1,\ldots,v_r)\in K$，令 $a=\sum_{j=1}^r\lambda_j^{-1/2} v_j u_j^*$，则 $a u_j=\lambda_j^{-1/2}v_j$，所以 $\pi(a)V1=(v_j)_j$。因此这个空间已经最小，维数为 $nr$。定理 44.2 的最小唯一性说明不能再用更小的最小膨胀。零特征值没有对应分量；若硬把该分量放进去，它不会被 $\pi(a)V1$ 生成。

</div>

<div data-mb-solution="ch44-ex04-answer" data-mb-for="ch44-ex04">

**44.4 解。** 把 $b\ge0$ 嵌入 $\operatorname{diag}(b,0)$，二阶正性推出 $\Phi(b)\ge0$。每个自伴元是两个正元之差，故像自伴，再分解一般元素的实部与虚部，可知伴随保持。题中块矩阵是行 $(a,1)$ 给出的平方，故其像
$$
\begin{pmatrix}\Phi(a^*a)&\Phi(a)^*\\\Phi(a)&I_H\end{pmatrix}
$$
为正。在向量 $(\xi,-\Phi(a)\xi)$ 上测试其二次型，得到 $\langle\xi,\Phi(a^*a)\xi\rangle-\|\Phi(a)\xi\|^2\ge0$；对所有 $\xi$ 成立即是所求。不额外假定完全正性。

</div>

<div data-mb-solution="ch44-ex05-answer" data-mb-for="ch44-ex05">

**44.5 解。** 用 $0\le VV^*\le\|V\|^2I_K$ 作夹乘，得到
$$
\Phi(a)^*\Phi(a)
=V^*\pi(a)^*VV^*\pi(a)V
\le\|V\|^2V^*\pi(a)^*\pi(a)V
=\|\Phi(1)\|\Phi(a^*a).
$$
给定例子用恒等表示和 $V=D$，于是 $\Phi(1)=D^2=\operatorname{diag}(4,1)$，$\|\Phi\|=4$。若删去因子，令 $a=I_2$，所需不等式变为 $D^4\le D^2$，在第一对角坐标读出 $16\le4$，故失败。保留因子时第一坐标恰取等，说明在这个例子中系数 $4$ 是最优的。

</div>

## 第四十五章

<div data-mb-solution="ch45-ex01-answer" data-mb-for="ch45-ex01">

**45.1 解。** 写 $p=(1/2,1/3,1/6)$。取 $K=\mathbb C^3$，$\pi(a)=\operatorname{diag}(a_1,a_2,a_3)$，$V1=(\sqrt{p_1},\sqrt{p_2},\sqrt{p_3})$。每个 $\sqrt{p_j}\ne0$，用只在一个坐标非零的 $a$ 可生成标准基，所以最小。交换子是对角矩阵，因为与三个坐标投影交换。故 $D=\operatorname{diag}(d_1,d_2,d_3)$，$0\le d_j\le1$，对应 $\Psi(a)=\sum_j q_j a_j$，其中 $q_j=d_jp_j$。因此恰允许 $0\le q_j\le p_j$，并有 $d_j=q_j/p_j$。若 $\Psi(1)=1$，则 $\sum_j q_j=\sum_j p_j=1$，各非负差 $p_j-q_j$ 的和为零，故每项相等，只有 $\Psi=\Phi$。

</div>

<div data-mb-solution="ch45-ex02-answer" data-mb-for="ch45-ex02">

**45.2 解。** 取 $\xi$ 使 $V\xi\ne0$。给任意 $w\in\mathbb C^n$，矩阵 $a=w(V\xi)^*/\|V\xi\|^2$ 满足 $aV\xi=w$。故 $K=\mathbb C^n$、$\pi(a)=a$ 已最小。与每个 $E_{ii}$ 交换迫使一个矩阵为对角，再与每个 $E_{ij}$ 交换迫使其对角元相同，所以 $\pi(M_n)'=\mathbb C I_n$。定理 45.1 给所有 $D=t I_n$，对应 $\Psi=t\Phi$，$0\le t\le1$。若 $V$ 是等距嵌入，则 $\Phi(1)=I_m$，由推论 45.2，纯性蕴含它是含幺凸集的极端点。

</div>

<div data-mb-solution="ch45-ex03-answer" data-mb-for="ch45-ex03">

**45.3 解。** 若 $D$ 为两份 $\mathbb C^2$ 之间的 $2\times2$ 块矩阵，要与 $a\oplus a$ 交换，等价于每一块与任意 $a$ 交换。由上一题的矩阵单位论证，各块只能是标量倍 $I_2$。特别地，取
$$
D=\begin{pmatrix}0&I_2\\I_2&0\end{pmatrix}
$$
非零且自伴，并有 $V^*DV=P_1P_2+P_2P_1=0$。所以极端性判据失败。令 $Z=P_1-P_2$，则 $Z^*=Z$、$Z^2=I_2$。恒等映射与 $a\mapsto ZaZ$ 都是含幺星同态，因而完全正；在 $E_{12}$ 上的值分别为 $E_{12}$ 和 $-E_{12}$，所以不同。直接展开 $(a+ZaZ)/2$，两项交叉块消去，结果是 $P_1aP_1+P_2aP_2$，给出所求平均。

</div>

<div data-mb-solution="ch45-ex04-answer" data-mb-for="ch45-ex04">

**45.4 解。** 恒等映射当然完全正。用矩阵单位展开
$$
\sum_{i,j=1}^2 E_{ij}^*a E_{ij}
=\sum_{i,j=1}^2 a_{ii}E_{jj}=\operatorname{Tr}(a)I_2;
$$
每项是固定矩阵的压缩，所以 $\Phi$ 也完全正。对 $a\ge0$，其最大特征值不超过两特征值之和 $\operatorname{Tr}(a)$，故 $R(a)=\operatorname{Tr}(a)I_2-a\ge0$。然而 $[E_{ij}]_{i,j=1}^2=\Omega\Omega^*$，其中 $\Omega=e_1\otimes e_1+e_2\otimes e_2$，是一个正元。对它逐块作用，
$$
R^{(2)}(\Omega\Omega^*)=I_2\otimes I_2-\Omega\Omega^*.
$$
因为 $\|\Omega\|^2=2$，右侧把 $\Omega$ 送到 $-\Omega$，不是正元。故 $R$ 不完全正，$\Psi$ 不从属于 $\Phi$，不能由定理 45.1 中的正收缩实现。逐点正序在这里不足以替换完全正序。

</div>

<div data-mb-solution="ch45-ex05-answer" data-mb-for="ch45-ex05">

**45.5 解。** 用 $\pi=\Phi$、$K=H=\mathbb C^2$、$V=I_2$，这是最小膨胀，因为 $\pi(1)VH=H$。取交换子中的 $D=\operatorname{diag}(1,0)$，则 $0\le D\le I_2$，且 $D\pi(a)=\operatorname{diag}(a_1,0)=\Psi(a)$，所以 $\Psi$ 在完全正序下从属于 $\Phi$。若 $\Psi=t\Phi$，测试 $(1,0)$ 得 $t=1$，测试 $(0,1)$ 又得 $t=0$，矛盾。尽管它不是纯映射，取 $V=I_2$ 时 (45.3) 的压缩就是 $D$ 本身，故只有 $D=0$ 可以通过零压缩测试。这说明 $\Phi$ 仍是含幺完全正凸集的极端点。

</div>

## 第四十六章

<div data-mb-solution="ch46-ex01-answer" data-mb-for="ch46-ex01">

**46.1 解。** 正性在 $t$ 和 $1-t$ 上分别给 $c\ge0$、$1-c\ge0$。反过来，一个正的仿射函数 $s(t)=\alpha+\beta t$ 的两个端点值均非负；若 $0\le c\le1$，则
$$
f(s)=(1-c)s(0)+cs(1)\ge0.
$$
得到两个延拓：$g_1(u)=u(c)$ 和 $g_2(u)=(1-c)u(0)+cu(1)$，其中 $u\in C([0,1])$。它们都正且在单位处取一，在每个仿射函数上相同；对 $u(t)=t^2$，两者分别为 $c^2$、$c$，在 $0<c<1$ 时不同。

</div>

<div data-mb-solution="ch46-ex02-answer" data-mb-for="ch46-ex02">

**46.2 解。** 因 $X=X^*$ 且 $X^2=I_2$，有 $I_2\pm X\ge0$。若存在所求映射，便有 $I_d\pm B\ge0$，即 $\|B\|\le1$。反过来，取 $X$ 的特征向量 $u_\pm=(1,\pm1)^{\mathsf T}/\sqrt2$，并令 $B_\pm=(I_d\pm B)/2\ge0$。定义
$$
\Phi(a)=\langle u_+,a u_+\rangle B_+
       +\langle u_-,a u_-\rangle B_-.
$$
在任一矩阵阶数，每个标量向量态给出的矩阵都正；再把标量系数乘以 $B_\pm$，相当于取该正矩阵与 $B_\pm$ 的张量积，仍正（两者的正平方根张量给出平方）。加和保持正性。所以 $\Phi$ 完全正，而且 $\Phi(I_2)=B_++B_-=I_d$，$\Phi(X)=B_+-B_-=B$。

</div>

<div data-mb-solution="ch46-ex03-answer" data-mb-for="ch46-ex03">

**46.3 解。** 对秩一正元 $Y=\xi\xi^*$，记 $\rho=[\operatorname{Tr}(Y_{ij})]_{i,j=1}^n$，则
$$
R_k^{(n)}(Y)=k\rho\otimes I_d-\xi\xi^*.
$$
将 $\xi$ 的系数矩阵作奇异值分解，得到 $\xi=\sum_{j=1}^r s_j u_j\otimes v_j$，其中两组向量各自正交归一、$s_j>0$、$r\le\min(n,d)$；零向量可直接处理。由 $v_j$ 的正交性，$\rho=\sum_j s_j^2u_j u_j^*$。对任意 $\eta$ 用 Cauchy–Schwarz 得
$$
|\langle\xi,\eta\rangle|^2
\le r\sum_{j=1}^r s_j^2 |\langle u_j\otimes v_j,\eta\rangle|^2
\le r\langle\eta,(\rho\otimes I_d)\eta\rangle.
$$
末步用每个 $v_jv_j^*\le I_d$。若 $n\le k$，则 $r\le k$，故 $R_k^{(n)}(Y)\ge0$。任意正矩阵是秩一正元的有限和，把结论线性相加即得保正。若 $n=k+1$，取 $\xi=\sum_{j=1}^{k+1}e_j\otimes e_j$（第二因子使用 $\mathbb C^d$ 的前 $k+1$ 个基向量）。此时 $\rho=I_{k+1}$，$\|\xi\|^2=k+1$，故 $R_k^{(k+1)}(\xi\xi^*)\xi=-\xi$，否定保正。因此命题 46.3 中只测第 $d$ 阶的结论，一般不能把 $d$ 换成更小的整数。

</div>

<div data-mb-solution="ch46-ex04-answer" data-mb-for="ch46-ex04">

**46.4 解。** 第一种延拓取恒等映射，第二种为 $a\mapsto E_{11}aE_{11}+E_{22}aE_{22}$。恒等显然完全正，而后一映射是两项固定矩阵夹乘之和，所以在每个矩阵阶数上保持正性。两者都含幺且固定所有对角矩阵，但在 $E_{12}$ 上分别为 $E_{12}$ 和 $0$，因而不同。Arveson 定理承诺的是存在性，而不是由局部值唯一确定扩展。

</div>

<div data-mb-solution="ch46-ex05-answer" data-mb-for="ch46-ex05">

**46.5 解。** 对 $X=[s_{ij}]\in M_n(\mathcal S)_+$，任取 $\xi=(\xi_1,\ldots,\xi_n)\in H^n$。令 $F$ 为这些向量的线性张成，它有限维。$\sum_{i,j}\langle\xi_i,\Phi(s_{ij})\xi_j\rangle$ 只测试这批向量，所以等于在对应的 $\Phi_F^{(n)}(X)\ge0$ 上的二次型，从而非负。所有向量都可如此测试，由极化说明 $\Phi^{(n)}(X)$ 为正；所有 $n$ 都成立即完全正。若每个压缩在单位上的值为 $I_F$，对任意 $\xi,\eta$ 选含这两个向量的有限维 $F$，得到 $\langle\xi,\Phi(1)\eta\rangle=\langle\xi,\eta\rangle$，所以 $\Phi(1)=I_H$。$H=0$ 时结论也成立。

</div>

## 第四十七章

<div data-mb-solution="ch47-ex01-answer" data-mb-for="ch47-ex01">

**47.1 解。** 在每个矩阵阶数上，两个坐标 $a_{11},a_{22}$ 的读数都是正的向量压缩，第三坐标是它们的凸组合，故也正。三个坐标排成对角得到完全正性。单位映成单位，且前两个坐标不变，所以 $E_t$ 幂等。值域都具有形状 $\operatorname{diag}(x,y,tx+(1-t)y)$。若 $t=0$ 或 $t=1$，第三坐标恒等于其中一个原坐标，逐坐标乘法仍保持这个形状。若 $0<t<1$，则 $\operatorname{diag}(1,0,t)$ 的平方的第三坐标是 $t^2$，不等于前两个坐标所要求的 $t$，所以值域不是子代数。

当取 $X\cdot Y=E_t(XY)$ 时，前两个坐标分别是原来前两坐标的乘积，第三坐标再由值域条件确定。所以前两坐标的映射是双射且保乘法、线性和伴随，并将单位送到 $(1,1)$。此外 $\|\operatorname{diag}(x,y,tx+(1-t)y)\|=\max(|x|,|y|)$，因为第三坐标的绝对值至多这个最大值。因此这是与 $\mathbb C^2$ 的等距星代数对应。

</div>

<div data-mb-solution="ch47-ex02-answer" data-mb-for="ch47-ex02">

**47.2 解。** 值域 $\mathcal N$ 恰为与所有 $P_j$ 交换的算子：若交换，则 $T=\sum_jP_jT=\sum_jP_jTP_j$；反过来，正交性给每个这样的和与 $P_j$ 交换。故它是含幺闭星子代数。$E(T)=\sum_jP_jTP_j$ 是有限项完全正映射之和，$E(I_H)=I_H$，且在 $\mathcal N$ 上恒等。所以它是含幺完全正投影，命题 47.1 给条件期望。若 $F$ 为任一条件期望，则 $P_j\in\mathcal N$，且
$$
P_jF(T)P_j=F(P_jTP_j)=P_jTP_j .
$$
因为 $F(T)$ 在 $\mathcal N$ 内，它由各对角块唯一决定，于是 $F=E$。到该忠实表示中的值域已经有条件期望，定理 47.3 给内射性。若 $H=0$，唯一性仍以零映射成立；此处内射性按定义 47.2 只讨论非零代数。

</div>

<div data-mb-solution="ch47-ex03-answer" data-mb-for="ch47-ex03">

**47.3 解。** 完全正映射的复合在每个矩阵阶数仍保正；它也含幺。$E$ 固定 $\mathcal N$，$F$ 固定 $\mathcal M$，所以 $F E$ 固定 $\mathcal M$，且取值于 $\mathcal M$，得到幂等性。于是命题 47.1 适用。也可直接用 $b,c\in\mathcal M$ 在两层中都可作为双模因子，得到 $F(E(bac))=bF(E(a))c$。若 $a\ge0$ 且 $F(E(a))=0$，则 $E(a)\ge0$，由 $F$ 忠实得 $E(a)=0$，再由 $E$ 忠实得 $a=0$。

</div>

<div data-mb-solution="ch47-ex04-answer" data-mb-for="ch47-ex04">

**47.4 解。** 固定点集合 $\mathcal A^G=\{a:\alpha_g(a)=a,\ g\in G\}$ 是共享单位的闭星子代数，因为每个 $\alpha_g$ 是连续星同态。对任意 $h\in G$，$\alpha_h$ 作用于平均后把 $\alpha_g$ 换成 $\alpha_{hg}$，而左乘是 $G$ 的置换；故 $E(a)$ 是固定点。每个固定点已被 $E$ 保持。星自同构完全正，凸平均也完全正并含幺，故 $E$ 是条件期望。若 $a\ge0$，所有 $\alpha_g(a)\ge0$，而单位群元项就是 $a$，故 $0\le a/|G|\le E(a)$。如果 $E(a)=0$，便有 $a=0$，证明忠实。

</div>

<div data-mb-solution="ch47-ex05-answer" data-mb-for="ch47-ex05">

**47.5 解。** 商 $\ell^\infty/c_0$ 非零且含幺，所以由命题 37.5 可取态。$q$ 是含幺星同态，$\omega$ 完全正（见练习 44.1），标量嵌入为常数序列也是含幺星同态。因此 $E$ 含幺且完全正；它固定常数序列并只取这类值，故是条件期望。$s_n=\mathbf1_{\{1,\ldots,n\}}$ 正且逐点递增，有公共上界 $1$。任何共同上界在第 $j$ 坐标必须不小于 $1$（选 $n\ge j$），故最小上界为 $1$。但每个 $s_n\in c_0$，所以 $E(s_n)=0$，而 $E(1)=1$。因此 $E(\sup_ns_n)\ne\sup_n E(s_n)$，不能由条件期望的定义推得这种上确界保持性。

</div>

## 第四十八章

<div data-mb-solution="ch48-ex01-answer" data-mb-for="ch48-ex01">

**48.1 解。** 对每个 $e_p\otimes e_q$，$X$ 只留下指标 $j=p$、$i=q$ 的一项，得到 $e_q\otimes e_p$；所以 $X$ 是酉且自伴、$X^2=I$、$\|X\|_{\min}=1$。$Y$ 只对 $p=q$ 的输入有作用，此时把 $e_p\otimes e_p$ 送到 $\Omega=\sum_i e_i\otimes e_i$。所以 $Y=\Omega\Omega^*$，且 $\|\Omega\|^2=n$，从而 $Y^2=nY$、$\|Y\|_{\min}=n$。$Y/n$ 是投影到 $\mathbb C\Omega$ 的秩一投影。若 $\xi=e_1\otimes e_2-e_2\otimes e_1$，则 $X\xi=-\xi$，给出负二次型，故 $X$ 不正。

</div>

<div data-mb-solution="ch48-ex02-answer" data-mb-for="ch48-ex02">

**48.2 解。** $\|z\|_{\min}\le\|z\|_{\max}$ 给出连续延拓，两种完备化中的运算都连续，所以该延拓 $Q$ 为星同态。其值域包含代数张量，因而在最小张量积中稠密。还需用 $C^*$ 结构证明值域闭：通过核的商得到一个单射星同态，其等距性见第四十三章；商是完备的 $C^*$ 代数，故等距像闭。现在稠密又闭便给满射。若 $Q$ 单射，等距性直接给 $\|z\|_{\max}=\|Q(z)\|_{\min}=\|z\|_{\min}$。仅稠密不够，例如 $\ell^2$ 上的对角收缩 $(x_n)\mapsto(x_n/n)$ 含所有有限支撑序列于值域，却不包含 $(1/n)_n\in\ell^2$，因为其预像必须是常数序列 $1$。

</div>

<div data-mb-solution="ch48-ex03-answer" data-mb-for="ch48-ex03">

**48.3 解。** 为 $\mathcal C$ 和 $\mathcal B$ 取忠实含幺表示 $\sigma,\rho$。$\theta$ 送出的张量在这个空间实现上的作用恰为 $((\sigma\theta)\odot\rho)(z)$，由 (48.2)，其范数不超过输入的最小范数。若 $\theta$ 单射，则 $\sigma\theta$ 是忠实含幺等距表示，因此按 (48.1) 的独立性，恰得到输入的最小范数。对于最大范数，任取目标中交换的 $(\sigma,\rho)$，拉回得到交换的 $(\sigma\theta,\rho)$；目标中这对的读数不超过输入的最大范数。对目标表示对取上确界即得收缩。后一证明只用拉回，不承诺每个输入的交换表示对都能从目标中得到。

</div>

<div data-mb-solution="ch48-ex04-answer" data-mb-for="ch48-ex04">

**48.4 解。** 取 GNS 含幺表示 $\pi_\varphi,\rho_\psi$ 及单位循环向量 $\xi_\varphi,\xi_\psi$。在它们的空间张量表示中，以单位向量 $\xi_\varphi\otimes\xi_\psi$ 取值，对简单张量恰为 $\varphi(a)\psi(b)$，有限和上给所求泛函。由 (48.2)，这个空间表示在最小范数下连续，所以延拓到完备化。于是该泛函是完备化的一个表示上的向量态：对平方非负且单位值为一。所需的是 (48.2) 对任意含幺表示的收缩性，不需要 GNS 自身忠实；忠实性只用于选择定义最小范数的初始表示。

</div>

<div data-mb-solution="ch48-ex05-answer" data-mb-for="ch48-ex05">

**48.5 解。** 在空间实现中，将 $\mathbb C^2$ 对角作用于 $\mathbb C^2$，则 $a_1\otimes q_1+a_2\otimes q_2$ 作用为两个算子的块对角直和，范数是 $\max(\|a_1\|,\|a_2\|)$。若 $\pi,\rho$ 是同一 Hilbert 空间上的交换表示对，$\rho(q_1),\rho(q_2)$ 为正交投影，和为单位，并与每个 $\pi(a)$ 交换。所以空间分解为两个不变分量，在第 $j$ 个分量上张量对应的算子就是 $\pi(a_j)$ 的限制，其范数不大于 $\|a_j\|$。故最大范数也至多为这个最大值，结合空间范数下界可知相等。$a_1\otimes q_1+a_2\otimes q_2\mapsto(a_1,a_2)$ 保持乘法和伴随且等距，直和值域已完备，因此完成后都是 $\mathcal A\oplus\mathcal A$。

</div>

## 第四十九章

<div data-mb-solution="ch49-ex01-answer" data-mb-for="ch49-ex01">

**49.1 解。** 用 $C(X)$ 在 $\ell^2(X)$ 上的坐标乘法表示：允许 $X$ 不可数，因为 $\ell^2(X)$ 仍有标准正交基。此表示含幺忠实，而 $\mathbb C^n\otimes\ell^2(X)$ 可按点分解为各 $\mathbb C^n$ 的 Hilbert 直和。在该分解下，所给算子逐点作用为 $[f_{ij}(x)]$，范数恰为各块范数的上确界；上界取平方和，下界在任一指定点的分量测试。命题 49.2 给最大范数同值。若 $n\ge2$，取所有 $f_{ij}$ 都为常数 $1$，则最大坐标范数是 $1$，但全部为一的 $n$ 阶矩阵在全一向量上的特征值为 $n$，且其余特征值为零，所以张量范数为 $n$。

</div>

<div data-mb-solution="ch49-ex02-answer" data-mb-for="ch49-ex02">

**49.2 解。** $\phi$ 是含幺星同态，故完全正。$\psi(a)$ 可写成 $\sum_j p_j(t)a_{jj}$，其中 $p_j$ 是网格的连续分段线性插值基函数（在 $x_j$ 处为一、其余节点为零）。这些权重非负且和为一，逐点按对角压缩再作凸组合，故每阶矩阵都保正，且保持单位。常数和一次函数本来就是分段线性的，所以 $\psi\phi$ 对 $1,t$ 精确。若 $l\le t\le r$ 是同一个长度 $1/m$ 的网格区间，$t^2$ 的端点线性插值为 $(l+r)t-lr$，与 $t^2$ 的差为
$$
(l+r)t-lr-t^2=(t-l)(r-t).
$$
这个非负二次函数在区间中点取最大 $(r-l)^2/4=1/(4m^2)$；所有区间同长，所以一致误差就是这个值。

</div>

<div data-mb-solution="ch49-ex03-answer" data-mb-for="ch49-ex03">

**49.3 解。** 按假设将 $\mathcal D$ 识别为 $\bigoplus_{j=1}^s M_{n_j}(\mathbb C)$。它是有限族有界算子代数的直积，由第四十七章的推论 47.4，$\mathcal D$ 内射。因此 $\operatorname{id}_{\mathcal D}$ 延拓为 $\mathcal A\to\mathcal D$ 的含幺完全正映射 $E$，它固定其值域，命题 47.1 给条件期望。对每个 $a\in F$，
$$
\|E(a)-a\|\le\|E(a-d_a)\|+\|d_a-a\|
\le2\|a-d_a\|<2\varepsilon/3.
$$
令 $N=\sum_j n_j$，把 $\mathcal D$ 以块对角嵌入到 $M_N$，记为 $\iota$。从 $M_N$ 取出这些对角块给 $\beta:M_N\to\mathcal D$；它完全正、含幺，因为每个块是等距包含的压缩，且在直积中逐块验正。$\beta\iota=\operatorname{id}_{\mathcal D}$。取 $\phi=\iota E$，$\psi$ 为 $\beta$ 后接 $\mathcal D\subset\mathcal A$，则两张图都含幺完全正，$\psi\phi=E$，上面的误差正好验证 (49.2)。

</div>

<div data-mb-solution="ch49-ex04-answer" data-mb-for="ch49-ex04">

**49.4 解。** 对角保留映射是两项投影压缩之和且含幺，因此完全正；命题 49.1 给两个范数下的收缩性。令 $x=E_{12}\otimes1_{\mathcal B}$、$y=E_{21}\otimes1_{\mathcal B}$。两者在 $\phi\odot\operatorname{id}$ 下都为零，但 $xy=E_{11}\otimes1_{\mathcal B}$ 被原样保留，而且由简单张量范数公式知它的范数为一。所以乘积的像不等于两个像的乘积。

</div>

<div data-mb-solution="ch49-ex05-answer" data-mb-for="ch49-ex05">

**49.5 解。** 令 $K=L\oplus L$，$\pi(a_1,a_2)=a_1 I_L\oplus a_2 I_L$，$V\xi=(\xi,\xi)/\sqrt2$。则 $V^*\pi(a_1,a_2)V=(a_1+a_2)I_L/2$。在 $\pi(1,0)V\xi$、$\pi(0,1)V\xi$ 上分别得到两个分量的全部向量，所以膨胀最小。取 $\widehat\rho(b)=\rho(b)\oplus\rho(b)$，它逐块与 $\pi(a_1,a_2)$ 的标量作用交换，且
$$
\widehat\rho(b)V\xi=(\rho(b)\xi,\rho(b)\xi)/\sqrt2=V\rho(b)\xi.
$$
这两个关系让它在生成向量上满足 (49.1)，稠密性说明正是该式所定义的表示。

</div>

## 第五十章

<div data-mb-solution="ch50-ex01-answer" data-mb-for="ch50-ex01">

**50.1 解。** 按练习 49.1 的识别，张量积是 $C([0,1],M_n(\mathbb C))$，商映射为 $x\mapsto x(0)$。核由所有在 $0$ 取零矩阵的连续函数组成，等价于每个矩阵条目都在 $\mathcal I$ 中。任一代表 $y$ 满足 $y(0)=x(0)$，故 $\|y\|_\infty\ge\|x(0)\|$。取常函数 $y(t)=x(0)$，其与 $x$ 之差在核内，且范数恰是 $\|x(0)\|$，因此商范数为此值，常函数是一个最小范数代表。

</div>

<div data-mb-solution="ch50-ex02-answer" data-mb-for="ch50-ex02">

**50.2 解。** 代数层面将每个 $((a_1,a_2)\otimes d)$ 送到 $(a_1\otimes d,a_2\otimes d)$，分量嵌入给出逆，所以是星同构。对最小范数，取 $\pi_1\oplus\pi_2$ 为 $\mathcal A$ 的忠实表示，与 $\mathcal D$ 的忠实表示在 Hilbert 张量积上作用。把空间依第一份直和分解后，表示算子是两个分量张量算子的直和，所以范数为两者较大者。

对最大范数，任取 $\mathcal A$ 与 $\mathcal D$ 的一个交换实现。中央投影 $(1,0)$、$(0,1)$ 的像相互正交、和为恒等，并与两份实现都交换。各自的像上分别留下 $\mathcal A_1$ 或 $\mathcal A_2$ 的含幺表示以及 $\mathcal D$ 的限制，仍是交换实现。于是这次测试值不超过两个分量的最大范数的较大者。反过来，任选一分量和 $\mathcal D$ 的交换实现，先经该分量的投影将它改成 $\mathcal A$ 的表示，就能把分量的每一次测试作为原张量的测试，因此上界可反取。两种范数都成为分量最大值，完成后得到所述直和。商映射在代数张量上是第二投影，连续延拓仍如此。

</div>

<div data-mb-solution="ch50-ex03-answer" data-mb-for="ch50-ex03">

**50.3 解。** 由定理 50.1，$\|q_{\max}(z)\|$ 是 $z+J_{\max}$ 的商范数，即 $\inf_{v\in J_{\max}}\|z+v\|_{\max}$。代数张量 $\mathcal I\odot\mathcal D$ 在此理想中稠密；对每个 $v\in J_{\max}$ 以代数张量在范数中逼近，在取范数时误差也不超过这次近似误差，所以两个下确界相同。对最小范数，任取 $v\in\mathcal I\odot\mathcal D$，有 $q_{\min}(z+v)=q_{\min}(z)$，且 $q_{\min}$ 收缩，因此右侧为左侧的下界。若 $\mathcal D$ 核，则推论 50.2 保证 $\ker q_{\min}=J_{\min}$，同一个商范数和稠密性论证得到等号；满足 (49.2) 亦足够。

</div>

<div data-mb-solution="ch50-ex04-answer" data-mb-for="ch50-ex04">

**50.4 解。** $q_{\min}$ 已是满星同态，其真实的核 $K=\ker q_{\min}$ 是闭双侧理想。目标与 $(\mathcal A\otimes_{\min}\mathcal D)/K$ 等距星同构。这一次只对该商应用练习 38.3：任取 $b$ 的代表并取其自伴部分，再施以 $t\mapsto\max(0,\min(t,\|b\|))$ 的连续函数演算，可使代表成为正元，范数不超过 $\|b\|$，且商中仍为 $b$。由商范数不增加得 $\|a\|=\|b\|$。$b=0$ 取零。这里用到的是 $K$，无需知道 $K$ 是否等于 $\overline{\mathcal I\odot\mathcal D}$，所以不必先知道 $\mathcal D$ 正合。

</div>

<div data-mb-solution="ch50-ex05-answer" data-mb-for="ch50-ex05">

**50.5 解。** 写 $z_0=\sum_i a_i\otimes d_i$。选 $\phi,\psi$ 在这个有限的 $\{d_i\}$ 上作逼近，使 $\sum_i\|a_i\|\|\psi\phi(d_i)-d_i\|<\eta$。由命题 50.3，
$$
v=(\operatorname{id}\otimes\psi)
   ((\operatorname{id}\otimes\phi)(z))
$$
属于 $\mathcal I\odot\mathcal D$：途中得到有限矩阵，逐个条目都在 $\mathcal I$。因为两张图都收缩， $\|v\|_{\min}\le\|z\|_{\min}$。误差把 $z_0$ 插入两次，则上界为 $2\|z-z_0\|_{\min}+\sum_i\|a_i\|\|\psi\phi(d_i)-d_i\|<3\eta$。第二个界来自回程整体是收缩；只根据误差使用三角不等式，至多知道 $\|v\|_{\min}<\|z\|_{\min}+3\eta$。

</div>

## 第五十一章

<div data-mb-solution="ch51-ex01-answer" data-mb-for="ch51-ex01">

**51.1 解。** 两个整数区间 $F_N$ 与 $k+F_N$ 的交集有 $\max(N-|k|,0)$ 个整数，因此系数为 $\max(1-|k|/N,0)$。若 $x=\sum_k a_k[k]$，则由每个 $\lambda_k$ 都酉，
$$
\|\psi_{F_N}\phi_{F_N}(\lambda(x))-\lambda(x)\|
\le \sum_k |a_k|\min(1,|k|/N)
\le \frac{\sum_k |k|\,|a_k|}{N}.
$$
只对有限支撑求和，所以右侧随 $N\to\infty$ 趋零。给有限 $K$，对称差比例为 $2\min(1,|k|/N)$，对 $k\in K$ 取最大，其值也随 $N$ 趋零。由此验证 Følner 条件。

</div>

<div data-mb-solution="ch51-ex02-answer" data-mb-for="ch51-ex02">

**51.2 解。** 当 $F=G$，对每个 $g$ 有 $gF=F$，所以 (51.2) 的系数都为一。在稠密的群多项式上 $\psi_F\phi_F$ 是恒等，连续性给整个约化群代数同样成立。此时压缩空间恰是整个 $\ell^2(G)$，所以 $\phi_F$ 就是原来的忠实表示作为到 $M_{|G|}$ 的包含。于是 $\phi_F\psi_F$ 是含幺完全正映射，取值于 $\phi_F(C_r^*(G))$，并由 $\psi_F\phi_F=\operatorname{id}$ 固定这个值域。该值域是闭星子代数，故由命题 47.1 得到条件期望。

</div>

<div data-mb-solution="ch51-ex03-answer" data-mb-for="ch51-ex03">

**51.3 解。** $\tau$ 是单位向量的读数，因此正且在单位处取一。对 $\lambda_g\lambda_h$，该读数为 $\mathbf1_{\{gh=e\}}$；因为 $gh=e$ 当且仅当 $hg=e$，它等于对 $\lambda_h\lambda_g$ 的读数。线性延拓到有限群多项式，再用乘法的范数连续性及该子代数稠密，得到 $\tau$ 是迹。又
$$
\tau(\lambda(x)^*\lambda(x))
=\|\lambda(x)\delta_e\|^2=\left\|\sum_g a_g\delta_g\right\|^2=\sum_g|a_g|^2.
$$
对任意 $h\in G$ 定义右平移 $R_h\delta_t=\delta_{t h^{-1}}$，则 $R_h$ 与每个 $\lambda_g$ 交换（两种次序都送到 $\delta_{gt h^{-1}}$），也与整个约化群代数交换。若 $\tau(T^*T)=0$，则 $T\delta_e=0$。每个标准基向量都是某个 $R_h\delta_e$，故 $T$ 消灭全部基向量，进而 $T=0$。对正元取平方根即可把这类平方的检验改写为上一章的忠实定义。

</div>

<div data-mb-solution="ch51-ex04-answer" data-mb-for="ch51-ex04">

**51.4 解。** $F$ 诱导的子图是有限森林，所以内边数 $E_{\mathrm{in}}$ 不多于 $|F|-1$。从 $F$ 内各顶点发出的 $4|F|$ 个邻接方向中，每条内边被计两次，每条出界边被计一次。因此出界边数不少于 $4|F|-2(|F|-1)=2|F|+2$。另一方面，对于每个 $s\in S$，$F$ 内被 $s$ 送到外面的顶点数正是 $|sF\setminus F|$；各出界边在从 $F$ 内端出发时只对应一个 $s$。故 $\sum_{s\in S}|sF\setminus F|\ge2|F|+2$。四项中至少一项不小于 $(2|F|+2)/4>|F|/2$。对 $K=S$ 和 $\varepsilon=1/2$，这样的窗口连单侧差的条件都不能满足，更不可能满足对称差条件。

</div>

<div data-mb-solution="ch51-ex05-answer" data-mb-for="ch51-ex05">

**51.5 解。** 记 $\epsilon(x)=\sum_g a_g$。它在群多项式上是含幺星同态，因为每个群基元素都送到标量 $1$，乘法把系数作卷积，而系数和相乘；取伴随使系数和共轭。对非空有限 $F$，
$$
\langle\zeta_F,\lambda(x)\zeta_F\rangle
=\sum_g a_g\,\frac{|gF\cap F|}{|F|}.
$$
这一读数的绝对值不超过 $\|\lambda(x)\|$。对该多项式的有限支撑取边界比例任意小的窗口，读数可任意接近 $\sum_g a_g$，从而 $|\epsilon(x)|\le\|\lambda(x)\|$。因此 $\epsilon$ 在约化范数下连续，唯一延拓到 $C_r^*(G)$；保持乘法与伴随由连续性保留，并且已在单位上取一。整个证明只用正则表示中的一类向量读数。

</div>

## 第五十二章

<div data-mb-solution="ch52-ex01-answer" data-mb-for="ch52-ex01">

**52.1 解。** 有
$$
p=\begin{pmatrix}1&0\\0&0\end{pmatrix},\quad
q=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix},\quad
pq=\tfrac12\begin{pmatrix}1&1\\0&0\end{pmatrix},\quad
qp=\tfrac12\begin{pmatrix}1&0\\1&0\end{pmatrix}.
$$
两条直线不同，交为零，线性张成是整个 $\mathbb C^2$，所以 $p\vee q=I_2$、$p\wedge q=0$。$pq$ 非零且不自伴，因此不可能是交投影。

</div>

<div data-mb-solution="ch52-ex02-answer" data-mb-for="ch52-ex02">

**52.2 解。** $qH$ 和 $rH$ 是不同的直线，张成 $\mathbb C^2$，所以 $q\vee r=I_2$，得到 $p\wedge(q\vee r)=p$。另一方面 $pH$ 分别与另外两条直线只交于零，所以 $p\wedge q=p\wedge r=0$，它们的上确界为零。两边不等，故投影格不满足这个分配律。

</div>

<div data-mb-solution="ch52-ex03-answer" data-mb-for="ch52-ex03">

**52.3 解。** 因 $h e_j$ 为 $e_j$ 的非零倍数，每个 $e_j$ 都在 $h$ 的像中，所以 $s(h)=I$。函数演算逐坐标给
$$
\left\|I-h(h+\varepsilon I)^{-1}\right\|
=\sup_{j\ge1}\frac{\varepsilon}{2^{-j}+\varepsilon}=1,
$$
因为分数不超过一且随 $j$ 趋向一。因此这个极限只有强收敛，范数距离并未缩小。若一个投影 $p$ 满足 $ph=h$，则它固定全部 $e_j$，从而 $p=I$；而 $I$ 不紧（标准正交基没有范数收敛子列），故在紧算子代数中没有这样的投影。

</div>

<div data-mb-solution="ch52-ex04-answer" data-mb-for="ch52-ex04">

**52.4 解。** $x e_1=0$、$x e_2=2e_1$、$x e_3=3e_2$，因此 $x^*x=\operatorname{diag}(0,4,9)$，$|x|=\operatorname{diag}(0,2,3)$。在 $|x|H$ 上，由 $v(|x|e_j)=xe_j$ 得 $ve_2=e_1$、$ve_3=e_2$，并在 $e_1$ 上为零。故 $v=E_{12}+E_{23}$、$v^*v=E_{22}+E_{33}$、$vv^*=E_{11}+E_{22}$。初始空间的正交补是 $\mathbb C e_1$，终止空间的正交补是 $\mathbb C e_3$。

</div>

<div data-mb-solution="ch52-ex05-answer" data-mb-for="ch52-ex05">

**52.5 解。** $x^*x=E_{22}$，所以 $|x|=E_{22}$。规范的 $v=E_{12}$，它在 $\mathbb C e_2$ 上将 $e_2$ 送到 $e_1$，在 $\mathbb C e_1$ 上为零，初始投影为 $E_{22}$。令 $w=E_{12}+E_{21}$，它交换两个基向量，因而是酉也是部分等距，且 $w E_{22}=E_{12}=x$。但 $w^*w=I_2\ne E_{22}$。分解等式只规定 $|x|H$ 上的作用，不规定 $\ker |x|$ 上的作用；初始投影条件恰好消掉了这部分自由度。

</div>

## 第五十三章

<div data-mb-solution="ch53-ex01-answer" data-mb-for="ch53-ex01">

**53.1 解。** 矩阵代数的中心是标量矩阵，因为与每个对角矩阵单位交换的矩阵必须对角，再与所有非对角矩阵单位交换使对角元相同。故 $M$ 的中心投影只逐块取零或单位，$z(p)=z(r)=I_2\oplus0$，$z(q)=0\oplus I_3$。实际取 $a=E_{12}\oplus0$，则 $par=E_{12}\oplus0$，非零；正交的 $p,r$ 仍在同一个中心块。$p$ 和 $q$ 位于不同分量，故对任意 $a$ 都有 $paq=0$，也可由 (53.1) 的中心支撑判据得到。

</div>

<div data-mb-solution="ch53-ex02-answer" data-mb-for="ch53-ex02">

**53.2 解。** 紧算子是有限秩算子的范数闭包，且有限秩算子和任意有界算子在任一侧相乘仍为有限秩；因此紧算子为范数闭双侧理想。无限维时单位不紧，因为在无限正交单位向量列上，像没有范数收敛子列，所以理想为真。取有限维子空间按包含关系定向，$p_F$ 为相应投影。$p_F$ 强收敛到单位，且 $\|p_FTp_F\|\le\|T\|$；对任一向量 $\xi$，
$$
\|(p_FTp_F-T)\xi\|
\le\|T\|\|(p_F-I)\xi\|+\|(p_F-I)T\xi\|\to0 .
$$
每个 $p_FTp_F$ 为有限秩，故 $T$ 是紧算子中一个有界网的强极限。它既是弱算子极限也是超弱极限，因此两种闭包都是整个 $\mathcal B(H)$。

</div>

<div data-mb-solution="ch53-ex03-answer" data-mb-for="ch53-ex03">

**53.3 解。** 在给定表示下，$M$ 恰是全直和 Hilbert 空间上与各分量投影交换的有界算子，所以它弱算子闭，是 von Neumann 代数。中心投影在每个矩阵块上必须为 $0$ 或 $I_{n_j}$（用与全部矩阵单位交换的检验），反过来任一这种选择都给中心投影。于是按定理 53.2，超弱闭理想对应子集 $S\subseteq J$，由所有在 $J\setminus S$ 上为零的族组成。相应商就是在补集坐标上的有界直积，商映射取这些坐标；若补集为空则商为零。

当 $J$ 无限时，还可取所有有限支撑族的范数闭包，这给一个范数闭理想。它包含每个单块，故若是某个中心投影生成的理想，则那个投影须在每块取一，从而理想必须是全代数。但单位族到任意有限支撑族的距离至少为一，故这个范数闭理想不含单位，并不是超弱闭理想。

</div>

<div data-mb-solution="ch53-ex04-answer" data-mb-for="ch53-ex04">

**53.4 解。** 取 $pH$ 中的单位向量 $u$ 及 $(I-p)H$ 中的单位向量 $v$，令 $\theta_{\xi,\eta}\zeta=\xi\langle\eta,\zeta\rangle$。$d=\theta_{u,u}$ 在角内，而 $\theta_{v,u}d=\theta_{v,u}$ 不在角内，因为其像在 $(I-p)H$，所以角不是左理想，当然不是双侧理想。由命题 53.3，它仍是两种意义下闭的遗传子代数。若某个双侧理想包含该角，它包含 $d$，故也包含
$$
\theta_{\xi,u}d\,\theta_{u,\eta}=\theta_{\xi,\eta}
$$
对所有 $\xi,\eta\in H$。这些算子张成有限秩算子；由练习 53.2 的有界压缩论证，任意 $T$ 是有限秩算子的弱算子极限。因此包含该角的最小弱算子闭双侧理想是整个 $\mathcal B(H)$。有限维时有限秩算子本来就是全代数，结论也成立。

</div>

<div data-mb-solution="ch53-ex05-answer" data-mb-for="ch53-ex05">

**53.5 解。** 若算子 $z$ 在 $\mathcal B(H)$ 的中心，则它与每个秩一正交投影交换，所以每一条直线都被 $z$ 保持。对线性无关的 $\xi,\eta$，比较 $z(\xi+\eta)$ 与 $z\xi+z\eta$，可知这两条直线上乘的标量相同。相关向量本来也给同一条直线，所以所有非零向量的标量都相同；一维时结论直接成立。因此中心正是 $\mathbb CI$。正规星同态的核超弱闭，由定理 53.2 对应一个中心投影，只有 $0,I$ 两个选择。含幺且 $K\ne0$ 排除整个代数为核，所以忠实。

当 $H$ 无限维时，Calkin 代数 $\mathcal B(H)/\mathcal K(H)$ 非零，且其商映射复合忠实含幺表示的核恰是非零真理想 $\mathcal K(H)$。如果复合是正规的，就会与刚证的忠实性矛盾。也可直接用有限秩投影强、超弱趋于单位，而其在复合映射下都等于零，单位的像却不是零。

</div>

## 第五十四章

<div data-mb-solution="ch54-ex01-answer" data-mb-for="ch54-ex01">

**54.1 解。** 若 $p\precsim q$，实现这一关系的部分等距将 $pH$ 等距送入 $qH$，故秩满足不等式。反过来，设 $pH$ 的一组正交标准基为 $u_1,\ldots,u_r$，在 $qH$ 中选正交单位向量 $w_1,\ldots,w_r$，令
$$
v=\sum_{j=1}^r w_j u_j^*.
$$
则 $v^*v=\sum_j u_ju_j^*=p$，$vv^*=\sum_j w_jw_j^*\le q$，从而 $p\precsim q$。若 $r=0$，空和给零实现；若两秩相等，末投影就是 $q$。

</div>

<div data-mb-solution="ch54-ex02-answer" data-mb-for="ch54-ex02">

**54.2 解。** 取 $p=E_{11}$、$q=I_2$，差是负的秩一投影，所以范数为一；二者秩分别为一、二，不可能酉等价。再取 $p=E_{11}$、$q=E_{22}$，差的两个特征值为 $1,-1$，范数仍为一；交换两个坐标的矩阵是把 $p$ 送到 $q$ 的酉元。因此测得距离为一时，两种结果都可能出现，命题 54.2 提供的是严格小于一的充分条件。

</div>

<div data-mb-solution="ch54-ex03-answer" data-mb-for="ch54-ex03">

**54.3 解。** 部分等距在直和中逐块满足初、末投影等式，所以若 $p\precsim q$，每个分块都要比较成功。但第一块的秩为 $2>1$，此方向失败；若 $q\precsim p$，第二块的秩为 $2>1$，此方向失败。取 $z=0\oplus I_3$，则 $zp=0\oplus E_{11}$、$zq=0\oplus(E_{11}+E_{22})$，$0\oplus E_{11}$ 直接实现 $zp\precsim zq$。在补中心投影上，$(1-z)q=E_{11}\oplus0$、$(1-z)p=I_2\oplus0$，用 $E_{11}\oplus0$ 实现反向比较。

</div>

<div data-mb-solution="ch54-ex04-answer" data-mb-for="ch54-ex04">

**54.4 解。** 取 $p=(I_2,0)$、$q=(0,I_2)$，则 $\tau(p)=\tau(q)=1/2$。若有 $v^*v=p$，则第二分量必为零，从而 $vv^*$ 的第二分量仍为零，不可能等于 $q$。也可看到它们的中心支撑分别是两个正交的中央单位。推论 54.4 要求整个代数是因子；这个直和有两个非零中心分量，各分量上的迹分配不同，相同的总迹不能补偿掉这一点。

</div>

<div data-mb-solution="ch54-ex05-answer" data-mb-for="ch54-ex05">

**54.5 解。** 若 $0\ne a\in qMp$，则 $ap=a=qa$，所以 $\overline{aH}\subseteq qH$、$\overline{|a|H}\subseteq pH$（$a$ 消灭 $(I-p)H$，从而 $|a|$ 也消灭它）。极分解 $a=v|a|$ 给非零部分等距 $v$，其初投影、末投影分别给 $p',q'$。反之，若 $v^*v=p'\le p$、$vv^*=q'\le q$ 且 $p'\ne0$，则 $qvp=v\ne0$，所以 $qMp\ne0$。由命题 53.1，$qMp=0$ 当且仅当 $z(p)z(q)=0$，正好刻画不存在这种公共等价子投影的情形。

</div>

## 第五十五章

<div data-mb-solution="ch55-ex01-answer" data-mb-for="ch55-ex01">

**55.1 解。** $S^*S=I$、$SS^*=q$，所以 $v=S$ 实现 $p\precsim q$；$w=q$ 的初投影和末投影都是 $q$，实现 $q\precsim p$。$u=wv=qS=S$，而 $p_0=p-ww^*=I-q=P_0$。因此 $p_n=S^nP_0(S^*)^n$ 投到 $\mathbb C e_n$，$r$ 是全体这些投影的和，即 $I$。公式得到 $t=vr+w^*(p-r)=S$，末投影就是 $q$。$w$ 是投影，消灭 $e_0$，所以它从头就不是在整个 $pH$ 上等距，初投影不可能是 $p$。

</div>

<div data-mb-solution="ch55-ex02-answer" data-mb-for="ch55-ex02">

**55.2 解。** 在 $p_\infty H$ 的可数正交基上取单边右移，再在正交补上置零，得到初投影 $p_\infty$、末投影 $p_\infty'<p_\infty$ 的部分等距 $v$。于是 $p_0\oplus v$ 实现 $p\sim p_0\oplus p_\infty'<p$，所以 $p$ 无限。若 $p_0=0$，在 $p_\infty H$ 中把标准基拆成偶数和奇数两份，由两个等距分别送入这两份，得到真无限性。若 $p_0\ne0$，任一个与 $p$ 等价的子投影在有限矩阵分量必须与 $p_0$ 等秩；在 $p_0$ 下，等秩只能是 $p_0$ 自身。因此两个这样的子投影在这一分量非零且重合，不可能正交，故 $p$ 不真无限。

</div>

<div data-mb-solution="ch55-ex03-answer" data-mb-for="ch55-ex03">

**55.3 解。** 若 $p$ 有限秩，则其真子投影的空间维数严格更小，不可能借部分等距与 $p$ 等价，故有限。若 $p$ 无限秩，则 $pH$ 有可数无限正交基；把该基分成两份各自与原基等势的子集，用单位基映射得到两个从 $pH$ 到这些子空间的等距，并在 $(pH)^\perp$ 上置零。这给 $p$ 下两份与它等价的正交投影，故真无限。

对表示的矩阵子代数，取 $p=E_{11}\otimes I$。其像空间 $\mathbb C e_1\otimes\ell^2(\mathbb N)$ 确为无限维。但在这个子代数内，投影、部分等距和它们的关系都由忠实星同构 $a\mapsto a\otimes I$ 从 $M_2(\mathbb C)$ 对应得到。$E_{11}$ 在 $M_2(\mathbb C)$ 内有限，所以同一个结论在表示后的子代数内仍成立。这说明无限性同时依赖投影与允许的实现算子。

</div>

<div data-mb-solution="ch55-ex04-answer" data-mb-for="ch55-ex04">

**55.4 解。** $w_n e_j=U_0^n e_{2j+1}=e_{2^n(2j+1)}$，故值域是由坐标集 $\{2^n(2j+1):j\ge0\}$ 对应基向量张成的闭子空间。每个正整数都唯一写成二的幂乘奇数，所以这些集合互不相交，并集是所有正整数。坐标 $0$ 不属于任何一个集合。由 (52.1)，这些末投影的上确界恰投到由所有正整数坐标张成的闭子空间，即 $I-P_0$。

</div>

<div data-mb-solution="ch55-ex05-answer" data-mb-for="ch55-ex05">

**55.5 解。** 若 $v^*v=p$、$vv^*\le q$，则 $z(q)v=v$，因为 $z(q)$ 覆盖 $v$ 的末投影。由 $z(q)$ 中心得到 $z(q)p=z(q)v^*v=v^*z(q)v=p$，即 $p\le z(q)$。中心支撑的最小性给 $z(p)\le z(q)$。若 $p\sim q$，再用 $v^*$ 得反向不等式，故两者相等。取 $M_2(\mathbb C)\oplus\mathbb C$ 中的 $p=E_{11}\oplus1$ 和 $q=I_2\oplus1$。二者在每块均非零，所以共同的中心支撑是整个单位；但在第一块秩是一与二，故不等价。

</div>

## 第五十六章

<div data-mb-solution="ch56-ex01-answer" data-mb-for="ch56-ex01">

**56.1 解。** 因 $G$ 有限，所有群多项式构成有限维子空间，已弱算子闭，所以 $L(G)$ 就等于其线性张成。三个共轭类分别是单位、换位、三循环，由定理 56.4 证明中的中心系数刻画，中心恰为 $I,s,t$ 的线性张成。每个换位平方为单位，六个由两个不同换位组成的有序积都是三循环；将两个因子的次序反过来得到逆元，所以两个三循环各出现三次。故 $s^2=3I+3t$。固定一个三循环后，右乘它将三个换位置换（各积仍为奇置换且不重复），两个三循环各给一份和，故 $st=2s$。若 $c$ 是其中一个三循环，则另一个是 $c^{-1}=c^2$，所以
$$
t^2=(\lambda_c+\lambda_{c^{-1}})^2=2I+\lambda_c+\lambda_{c^{-1}}=2I+t.
$$

</div>

<div data-mb-solution="ch56-ex02-answer" data-mb-for="ch56-ex02">

**56.2 解。** $T\delta_y=\sum_g a_g\delta_{gy}$。取第 $x$ 个坐标，只在 $g=xy^{-1}$ 时保留系数，所以得到 $\langle\delta_x,T\delta_y\rangle=a_{xy^{-1}}$。又 $T^*=\sum_g\overline{a_g}\lambda_{g^{-1}}$，因此 $\widehat{T^*}(h)=\overline{a_{h^{-1}}}$。由 (56.1) 的平方和公式和映射 $h\mapsto h^{-1}$ 是双射，
$$
\tau(TT^*)=\sum_h|a_{h^{-1}}|^2=\sum_h |a_h|^2=\tau(T^*T).
$$
若把 $xy^{-1}$ 改作 $y^{-1}x$，不交换时一般会读到另一个不同的群元素。

</div>

<div data-mb-solution="ch56-ex03-answer" data-mb-for="ch56-ex03">

**56.3 解。** 由于 $z$ 是中心群元，有 $\lambda_g\lambda_z=\lambda_z\lambda_g$ 对每个 $g$ 成立，故定理 56.4 的证明给 $\lambda_z$ 位于 $L(G)$ 的中心。由于 $\lambda_z\delta_e=\delta_z$ 且 $z\ne e$，它不是标量单位。若 $G$ 交换，则群多项式两两交换；固定一个多项式把另一因子弱逼近，再固定任意已得到的元素把第一因子弱逼近，交换等式保持，因此 $L(G)$ 交换。交换代数的中心就是自身，所以要成为因子必须等于 $\mathbb CI$。只要有非单位元素，上面的中心元即否定这一点；反之平凡群的代数确是 $\mathbb C$，是因子。

</div>

<div data-mb-solution="ch56-ex04-answer" data-mb-for="ch56-ex04">

**56.4 解。** 若 $g$ 的约化词首字母为 $u$、末字母为 $v$，从四个字母（两生成元及其逆）中选 $s\notin\{u^{-1},v\}$，至少还剩两个选择。则 $s$ 与 $g$ 起始相接处不会消去，而 $g$ 末尾与 $s^{-1}$ 相接处也不会消去。并且 $s^m$ 自身以及 $s^{-m}$ 自身均不含相邻逆字母。所以这个共轭词的约化长度是 $\ell(g)+2m$，对 $m\ge1$ 彼此不同，对应不同群元素。每个 $g\ne e$ 的共轭类由此无限，定理 56.4 给 $L(F_2)$ 是因子。

</div>

<div data-mb-solution="ch56-ex05-answer" data-mb-for="ch56-ex05">

**56.5 解。** 由单位向量读数，
$$
\tau(S^*T)=\langle S\delta_e,T\delta_e\rangle
=\sum_g\overline{\widehat S(g)}\widehat T(g).
$$
两族系数都平方可和，因此右侧绝对可和，由 Cauchy–Schwarz 控制。$T_F$ 的群系数在 $F$ 内与 $T$ 相同、外部为零，所以 (56.1) 给
$$
\tau((T-T_F)^*(T-T_F))=\sum_{g\notin F}|\widehat T(g)|^2.
$$
平方和有限，故给任意 $\varepsilon>0$ 可取有限 $F_0$ 使尾和小于 $\varepsilon$。当 $F\supseteq F_0$，尾和也小于 $\varepsilon$，证明所述网收敛。这里只得到迹平方范数收敛，没有比较算子范数所需的上界。

</div>

## 第五十七章

<div data-mb-solution="ch57-ex01-answer" data-mb-for="ch57-ex01">

**57.1 解。** 投影由酉基变换化为 $\operatorname{diag}(\underbrace{1,\ldots,1}_{r},0,\ldots,0)$，其中 $r$ 为整数秩，归一化迹为 $r/n$。这些值都可用对角投影取到，所以集合恰为 $\{0,1/n,\ldots,1\}$。非零投影极小当且仅当秩为一，因为秩至少为二时可截取一条真直线，而秩一投影下没有非零的真子投影，因此极小投影迹为 $1/n$。同秩投影可用各自的正交基构造部分等距（练习 54.1）；不同秩则不能在两个像空间之间建立等距双射，故不等价。

</div>

<div data-mb-solution="ch57-ex02-answer" data-mb-for="ch57-ex02">

**57.2 解。** 由连续迹刻度，先取 $p_1$ 的迹为 $1/n$；若已取正交 $p_1,\ldots,p_k$，剩余投影的迹是 $1-k/n$，在其中再取迹为 $1/n$ 的子投影。这样得到 $n$ 份。它们和的迹为一，忠实性给和为单位。推论 54.4 说明各 $p_i$ 等价，故可取 $v_i^*v_i=p_1$、$v_iv_i^*=p_i$。令 $e_{ij}=v_iv_j^*$，验证 $e_{ij}e_{kl}=\delta_{jk}e_{il}$、$e_{ij}^*=e_{ji}$，且对角和为一。逐项乘 $v_i^*,v_j$ 可确认这些矩阵单位线性无关，于是它们的线性张成是一个含幺的 $M_n(\mathbb C)$ 副本。这个副本里的秩一投影是相对于副本而言的极小投影，而在 $M$ 里不极小：由命题 57.2 它下面还能找迹 $1/(2n)$ 的非零真子投影。所以副本不是整个 $M$。

</div>

<div data-mb-solution="ch57-ex03-answer" data-mb-for="ch57-ex03">

**57.3 解。** 按给定次序逐项构造：从 $p$ 中先取迹 $t_1$ 的 $q_1$；若已得到 $q_1,\ldots,q_{k-1}$，则剩余投影 $p-\sum_{i<k}q_i$ 的迹为 $\tau(p)-\sum_{i<k}t_i\ge t_k$，用命题 57.2 取其中的 $q_k$。这样每次新投影都与此前各项正交。当 $t_k=0$ 时就取零。余下投影是 $p-\sum_i q_i$，迹为 $\tau(p)-\sum_i t_i$。等价必要地要求所有迹相同，反过来若所有规定的迹都相同，则构造完成后由推论 54.4 它们两两等价；这包括全为零的情形。

</div>

<div data-mb-solution="ch57-ex04-answer" data-mb-for="ch57-ex04">

**57.4 解。** 由定义 $q_0=I$、$q_4=0$。在 $j=1,2,3$ 时，正部的支撑只保留严格大于 $j/4$ 的特征值所对应坐标，所以
$$
q_1=\operatorname{diag}(0,0,1,1),\qquad
q_2=q_3=\operatorname{diag}(0,0,0,1).
$$
第三个坐标的特征值 $1/2$ 恰等于 $j=2$ 的阈值，于是它不在 $q_2$ 中。代入分块和得 $b_4=\operatorname{diag}(0,0,1/4,3/4)$，从而 $a-b_4=\operatorname{diag}(0,1/5,1/4,1/4)$，范数为 $1/4$。本例说明一般误差上界为 $1/m$ 而非严格小于 $1/m$；使用正部支撑时，精确落在网格右端点的谱值可能被前一块记录。

</div>

<div data-mb-solution="ch57-ex05-answer" data-mb-for="ch57-ex05">

**57.5 解。** 命题 56.2 给 $L(G)$ 的忠实正规迹，练习 56.4 证明自由群 $F_2$ 满足 ICC，故 $L(F_2)$ 是因子。群元素无限，而任何有限线性关系 $\sum_g a_g\lambda_g=0$ 在 $\delta_e$ 上给 $\sum_g a_g\delta_g=0$，迫使各系数都为零，所以 $L(F_2)$ 无限维。若它有极小投影，命题 57.1 就会给一个有限矩阵代数的同构，与无限维矛盾。因此它没有极小投影，是本章意义下的 $\mathrm{II}_1$ 因子。由推论 54.4，两个投影等价当且仅当正则迹相等；由命题 57.2 取 $p=1$，投影可取的迹值恰为整个 $[0,1]$。定理 57.3 还说明其归一化迹态唯一。

</div>

## 第五十八章

<div data-mb-solution="ch58-ex01-answer" data-mb-for="ch58-ex01">

**58.1 解。** 写 $E_N(x)=\operatorname{diag}(b_1,b_2)$。在 (58.1) 中分别取 $y=E_{11},E_{22}$，归一化迹给 $b_1/2=x_{11}/2$、$b_2/2=x_{22}/2$，故 $E_N(x)=\operatorname{diag}(x_{11},x_{22})$。差矩阵只有两个非对角条目，平方范数为
$$
\|x-E_N(x)\|_2^2=\tfrac12(|x_{12}|^2+|x_{21}|^2).
$$
一般矩阵不需要自伴，两个非对角条目可独立指定。

</div>

<div data-mb-solution="ch58-ex02-answer" data-mb-for="ch58-ex02">

**58.2 解。** 练习 47.2 已给定该分块公式为条件期望；由迹性质，
$$
\tau\!\left(\sum_jp_jxp_j\right)=\sum_j\tau(xp_j)=\tau(x).
$$
所以由定理 58.2 的唯一性，它就是 $E_N$。对 $x_{ij}=p_i x p_j$，若 $i\ne k$，有 $x_{ij}^*x_{kl}=0$；若 $j\ne l$，即使 $i=k$，循环移动末端投影得到 $\tau(x_{ij}^*x_{kl})=0$。因此不同的 $(i,j)$ 给迹平方空间中的正交块。由于 $x=\sum_{ij}x_{ij}$，减去对角块后只剩 $i\ne j$ 的项，它们的迹平方范数平方直接相加，得到所求。

</div>

<div data-mb-solution="ch58-ex03-answer" data-mb-for="ch58-ex03">

**58.3 解。** 由于 $E_N(x)=P_N x$，正交分解给
$$
\tau(x^*x)=\|x\|_2^2
=\|E_N(x)\|_2^2+\|x-E_N(x)\|_2^2.
$$
由忠实性，最后一项为零恰等价于 $x=E_N(x)$，也就是 $x\in N$。给定的 $x$ 是秩一投影，故 $\tau(x^*x)=1/2$；$E_N(x)=I_2/2$，所以 $\tau(E_N(x)^*E_N(x))=1/4$。虽然期望保留 $x$ 的迹，却未保持其平方的迹。

</div>

<div data-mb-solution="ch58-ex04-answer" data-mb-for="ch58-ex04">

**58.4 解。** $p$ 是投影，$b=2p-(I-p)$，故谱为 $2,-1$，裁剪到 $[0,1]$ 给 $c=p$。此时 $x$ 与 $p$ 不交换。记归一化迹为 $\tau$，则 $\tau(x^2)=1/2$、$\tau(b^2)=5/2$、$\tau(xb)=1/4$。因此
$$
\|x-b\|_2^2=1/2+5/2-2(1/4)=5/2.
$$
对 $c$，$\tau(c^2)=1/2$、$\tau(xc)=1/4$，故 $\|x-c\|_2^2=1/2+1/2-2(1/4)=1/2$。裁剪确使误差下降。也可计算 $d_+=p$、$d_-=I-p$ 后代入引理 58.1 的展开，两误差之差恰为 $2$。

</div>

<div data-mb-solution="ch58-ex05-answer" data-mb-for="ch58-ex05">

**58.5 解。** $E_N(x)$ 是标量倍 $I$，在 (58.1) 中取 $y=I$ 可知标量必为 $\tau(x)$，所以 $E_N(x)=\tau(x)I$。正交分解给误差平方 $\tau(x^*x)-\|\tau(x)I\|_2^2=\tau(x^*x)-|\tau(x)|^2$，因为 $\tau(I)=1$。若该量为零，忠实性给 $x=\tau(x)I$，即 $x$ 是标量单位；反向也成立。

</div>

## 第五十九章

<div data-mb-solution="ch59-ex01-answer" data-mb-for="ch59-ex01">

**59.1 解。** 记 $r=\cos\theta$、$s=\sin\theta$。在给定坐标下，
$$
P=\begin{pmatrix}1&0\\0&0\end{pmatrix},\qquad
Q=\begin{pmatrix}r^2&rs\\rs&s^2\end{pmatrix},\qquad
PQ=\begin{pmatrix}r^2&rs\\0&0\end{pmatrix}.
$$
相乘一次多出因子 $r^2$，所以 $(PQ)^m=r^{2m-2}PQ$。其唯一非零奇异值为 $r^{2m-2}\sqrt{r^4+r^2s^2}=r^{2m-1}$。两条不同直线的交为零，于是 $R=0$、$c=r$，与 (59.1) 一致。

</div>

<div data-mb-solution="ch59-ex02-answer" data-mb-for="ch59-ex02">

**59.2 解。** 记 $r=\cos(2\theta)$、$s=\sin(2\theta)$，令 $W=rZ+sX$。$E_2(Z)=\langle W,Z\rangle_2 W=rW$，因为 $Z$ 与单位正交。又 $E_1(W)=rZ$，故 $(E_1E_2)(Z)=r^2 Z$，反复便得 $(E_1E_2)^m(Z)=r^{2m}Z$，其迹平方范数为 $|r|^{2m}$。交代数的期望在 $Z$ 上为零。对于所有迹平方单位向量的统一界是 $|r|^{2m-1}$；当 $0<|r|<1$ 时，该特定输入 $Z$ 的误差严格更小，少一个因子 $|r|$。当 $r=0$ 时两者都为零。

</div>

<div data-mb-solution="ch59-ex03-answer" data-mb-for="ch59-ex03">

**59.3 解。** 把有界直积表示在 $\bigoplus_{k\ge1}\mathbb C^2$ 上；它及所给逐块子代数均弱算子闭，因为块对角条件与每个有限块内的线性闭条件都可用矩阵元写出。迹由直接和上的正迹类算子 $\bigoplus_{k\ge1}2^{-k-1}I_2$ 给出，因此正规。各权重正，故迹忠实。逐块的两个子代数交为标量矩阵，所以 $N_1\cap N_2=\{(a_kI_2)_k:\sup_k|a_k|<\infty\}$。由于有限支撑族在迹平方空间稠密，该空间就是各块迹平方空间的带权 Hilbert 直和，各投影对应逐块正交投影。因此 (59.4) 中的范数是块范数的上确界：
$$
c=\sup_{k\ge1}\cos(2\theta_k)=\sup_{k\ge1}\cos(1/(2k))=1.
$$
虽然每块的余弦都严格小于一，但没有共同的严格上界。定理 59.2 仍保证每个固定输入迹平方收敛；也可先用有限块近似，再用共同的收缩性控制尾项。由 (59.4)，对所有固定 $m$，整体迹平方算子范数误差依旧为一。

</div>

<div data-mb-solution="ch59-ex04-answer" data-mb-for="ch59-ex04">

**59.4 解。** 由于 $L^2(N_1,\tau)\subseteq L^2(N_2,\tau)$，在第一个空间上的向量全部由 $P_2$ 固定，故 $P_2P_1=P_1$。取伴随得 $P_1P_2=P_1$。限制到 $M$ 就得到两种次序的期望复合都为 $E_1$。此时交子代数是 $N_1$，所以 (59.4) 给 $c=\|P_1-P_1\|=0$。

</div>

<div data-mb-solution="ch59-ex05-answer" data-mb-for="ch59-ex05">

**59.5 解。** 若 $E_1,E_2$ 交换，则它们在稠密子空间 $M$ 上的迹平方投影复合交换；由有界性延到整个 $L^2$。交换的正交投影之积是到值域交的正交投影，由 (59.2) 它是 $P_N$，限制到 $M$ 得 $E_1E_2=E_N$。反过来，若在 $M$ 上有此积等式，连续延拓给 $P_1P_2=P_N$；取伴随即得 $P_2P_1=P_N$。因此在 $M$ 上交换。若不交换，命题 59.1 的证明只用两个正交投影的自伴和幂等性，不要求交换，因此交替投影仍有强极限，定理 59.2 仍适用。

</div>

## 第六十章

<div data-mb-solution="ch60-ex01-answer" data-mb-for="ch60-ex01">

**60.1 解。** 由 $\operatorname{tr}_n(E_{ij}^*E_{kl})=\delta_{ik}\delta_{jl}/n$，$\sqrt n E_{ij}$ 是正交标准基。在 $\sqrt n E_{ij}\mapsto e_i\otimes e_j$ 的识别下，
$$
L_a E_{ij}=\sum_k a_{ki} E_{kj},\qquad
R_b E_{ij}=\sum_l b_{jl}E_{il}.
$$
前者只在第一因子作用，后者在第二因子的列 $j$ 上给坐标 $l$ 的值 $b_{jl}$，所以分别得到 $L_a=a\otimes I_n$、$R_b=I_n\otimes b^{\mathsf T}$。右侧出现转置，正与右乘反转乘法顺序相符。

</div>

<div data-mb-solution="ch60-ex02-answer" data-mb-for="ch60-ex02">

**60.2 解。** 由正则迹，$\|x\delta_e\|^2=\tau(x^*x)=\|x\|_2^2$，所以映射等距。对每个 $g$，$\lambda_g\delta_e=\delta_g$，故像含全部标准基的有限线性张成；延拓后既等距又具有稠密像，因而是酉同构。左乘 $\lambda_g$ 送 $x$ 到 $\lambda_gx$，故酉识别后就是左正则算子 $\lambda_g$。对右乘，
$$
(x\lambda_g)\delta_e=x\delta_g=R_{g^{-1}}(x\delta_e),
$$
末步使用第五十六章定义的右正则表示 $R_h\delta_t=\delta_{th^{-1}}$ 与 $x$ 交换。因此右乘 $\lambda_g$ 对应右正则表示的 $R_{g^{-1}}$，要注意群标的逆与右乘反表示一致。

</div>

<div data-mb-solution="ch60-ex03-answer" data-mb-for="ch60-ex03">

**60.3 解。** 迹平方范数为 $\|x\|_2^2=\sum_j2^{-j}|x_j|^2$。有限支撑序列已在 $M$ 中，且在所有满足此平方和有限的序列中稠密，所以完备化恰是相应的加权 $\ell^2$。右乘逐坐标进行。若 $\sup_j|\xi_j|\le C$，则逐项平方和给 $\|\xi x\|_2\le C\|x\|_2$。反过来，令 $x$ 为第 $j$ 个坐标的指示序列，则 $\|\xi x\|_2=2^{-j/2}|\xi_j|$、$\|x\|_2=2^{-j/2}$，故 (60.1) 迫使 $|\xi_j|\le C$ 对所有 $j$ 成立。取 $\xi_j=j$，$\sum_j j^2 2^{-j}<\infty$（例如用比值判别），但坐标无共同界，故它不是右有界向量。

</div>

<div data-mb-solution="ch60-ex04-answer" data-mb-for="ch60-ex04">

**60.4 解。** 因 $\||a|\|=\|a\|>t$，$\sigma(|a|)$ 的最大点严格大于 $t$，所以 $(|a|-tI)_+\ne0$，其支撑 $p\ne0$。又 $(tI-|a|)_+$ 与生成 $p$ 的正部相乘为零，故它在 $pH$ 上为零，从而 $|a|p\ge t p$。$p$ 与 $|a|$ 交换，因此 $p|a|^2p\ge t^2 p$。由忠实性有 $\|p\|_2>0$，并且
$$
\left\|L_a\frac{p}{\|p\|_2}\right\|_2^2
=\frac{\tau(p|a|^2p)}{\tau(p)}\ge t^2.
$$
故 $\|L_a\|\ge t$。令 $t\uparrow\|a\|$，再结合左乘估计 $\|L_a\|\le\|a\|$，即得等距。

</div>

<div data-mb-solution="ch60-ex05-answer" data-mb-for="ch60-ex05">

**60.5 解。** 若 $L_a=R_b$，作用于单位向量 $\Omega$ 给 $a=b$ 作为迹平方向量；忠实性使它们作为原代数元素也相等。再作用于任意 $x\in M$，得到 $ax=xa$，所以 $a\in Z(M)$。反过来，若 $a$ 中心，则左右乘在稠密的 $M$ 上完全相同，故 $L_a=R_a$。因此交空间正是 $L(Z(M))$。若 $M$ 为因子，中心仅为 $\mathbb CI$，所以交空间就是 $K$ 上的标量恒等算子。

</div>

## 第六十一章

<div data-mb-solution="ch61-ex01-answer" data-mb-for="ch61-ex01">

**61.1 解。** 由于 $\tau(nDx)=\operatorname{Tr}(Dx)$，对应的密度元为 $a=nD$。$D$ 正且 $\operatorname{Tr}(D)=1$，所以 $\|a\|_1=\tau(nD)=1$。可取平方根向量 $\xi=(nD)^{1/2}$，它属于 $M_+$。迹性质给
$$
\langle\xi,L_x\xi\rangle_2
=\tau((nD)^{1/2}x(nD)^{1/2})
=\tau(nDx)=\omega(x).
$$
并且 $\|\xi\|_2^2=\tau(nD)=1$。归一化迹与未归一化迹的选择改变密度元的因子 $n$，不是在两个表示中改变同一条态。

</div>

<div data-mb-solution="ch61-ex02-answer" data-mb-for="ch61-ex02">

**61.2 解。** $x^*x=E_{22}$、$y^*y=E_{11}$，所以 $\|x\|_2=\|y\|_2=1/\sqrt n$。而 $xy=E_{11}$ 是正投影，故 $\|xy\|_1=\tau(E_{11})=1/n=\|x\|_2\|y\|_2$。等号在非零元素上实现，因此如果把不等式右侧统一乘一个小于一的常数，这个例子就会违反它。

</div>

<div data-mb-solution="ch61-ex03-answer" data-mb-for="ch61-ex03">

**61.3 解。** 在该交换代数上，迹范数、迹平方范数分别是对应权重的 $\ell^1$ 范数、$\ell^2$ 范数；有限支撑序列均在 $M$ 中，且在这两种相应序列空间中稠密，所以其完备化就是这两个空间。给定的 $a$ 有
$$
\sum_{j\ge1}2^{-j}a_j=\sum_{j\ge1}2^{-j/2}=\sqrt2+1=:A<\infty,\qquad
\sum_{j\ge1}2^{-j} a_j^2=\sum_{j\ge1}1=\infty .
$$
故正密度 $a$ 可积但不平方可积。将之除以 $A$，得到正规态 $\omega(x)=A^{-1}\sum_j 2^{-j/2}x_j$。其正向量取 $\xi_j=2^{j/4}/\sqrt A$，于是 $\sum_j2^{-j}|\xi_j|^2=1$，而对每个有界 $x$，$\langle \xi,L_x\xi\rangle_2=A^{-1}\sum_j2^{-j/2}x_j$，恰为此态。

</div>

<div data-mb-solution="ch61-ex04-answer" data-mb-for="ch61-ex04">

**61.4 解。** 由 $pq=qp=0$，$a^{1/2}=\sqrt\alpha p$、$b^{1/2}=\sqrt\beta q$，故
$$
\|a^{1/2}-b^{1/2}\|_2^2=\alpha\tau(p)+\beta\tau(q).
$$
另一方面，$a-b$ 在两块上分别为非负、非正，且在正交补为零，所以 $|a-b|=\alpha p+\beta q$，其迹范数同为 $\alpha\tau(p)+\beta\tau(q)$。例如取两个非零正交投影并取 $\alpha=\beta=1$，由忠实性知共同数值严格为正，故任何统一小于一的系数都会使不等式失败。

</div>

<div data-mb-solution="ch61-ex05-answer" data-mb-for="ch61-ex05">

**61.5 解。** 令 $\xi$ 为定理 61.4 的正向量。第六十章的反酉对合 $J$ 固定正元，因此固定其迹平方闭包中的 $\xi$，且 $JR_xJ=L_{x^*}$。于是
$$
\|\xi x\|_2^2=\|J R_x \xi\|_2^2=\|L_{x^*}\xi\|_2^2
=\omega(xx^*)\le C\tau(xx^*)=C\|x\|_2^2.
$$
由定理 60.2，$\xi$ 来自某个 $b\in M$，且 $\|b\|\le\sqrt C$。$J\xi=\xi$ 及忠实性给 $b=b^*$。取 $M_+$ 中的一列 $b_j\to \xi$ 于迹平方范数，令 $h=b_-\in M_+$。则 $\tau(h b_j)\ge0$，取迹平方内积极限得 $\tau(hb)\ge0$。但 $\tau(hb)=-\tau(h^2)$，由忠实性得 $h=0$，所以 $b\ge0$。令 $d=b^2$，则 $0\le d\le CI$，并由 (61.3) 和迹性质得 $\omega(x)=\tau(bxb)=\tau(dx)$。若 $d'$ 是另一个这样的密度，取 $x=d-d'$ 测试差的配对，可知 $\tau((d-d')^2)=0$，由忠实性得到 $d=d'$。整个证明没有把正向量的闭包条件直接当作算子正性，而是用负部实际检测。

</div>

## 第六十二章

<div data-mb-solution="ch62-ex01-answer" data-mb-for="ch62-ex01">

**62.1 解。** 写 $h_1=3/2$、$h_2=1/2$。$L_h R_{h^{-1}}$ 在 $E_{ij}$ 上乘的标量为 $h_i/h_j$，所以
$$
\Delta(E_{11})=E_{11},\quad\Delta(E_{22})=E_{22},\quad
\Delta(E_{12})=3E_{12},\quad\Delta(E_{21})=\tfrac13 E_{21}.
$$
特征值为 $1$（重数二）、$3$、$1/3$。由 $S=J\Delta^{1/2}$，$S(E_{ij})=(h_i/h_j)^{1/2}E_{ji}$，对系数的作用反线性。因此 $S$ 固定两个对角矩阵单位，另外将 $E_{12}$ 送到 $\sqrt3 E_{21}$、将 $E_{21}$ 送到 $E_{12}/\sqrt3$。而
$\sigma_t(E_{ij})=(h_i/h_j)^{it} E_{ij}$，
故两个对角单位固定，非对角的相位分别为 $3^{it}$、$3^{-it}$。

</div>

<div data-mb-solution="ch62-ex02-answer" data-mb-for="ch62-ex02">

**62.2 解。** 若 $h=I$，则 $\omega=\tau$、$\Omega_h=I$、$\Delta=L_I R_I=I_K$，$S=J$，$\sigma_t$ 全部为恒等，中心化子为整个 $M$。若 $h$ 中心，虽然向量 $\Omega_h$ 不一定等于单位，但是对每个 $x\in M$，$hx=xh$，故 $L_h=R_h$（在稠密的 $M$ 上核对后延拓）。于是 $\Delta=L_hR_{h^{-1}}=R_h R_{h^{-1}}=I_K$；此时模演化仍为恒等。中心中的密度不会破坏迹性质。

</div>

<div data-mb-solution="ch62-ex03-answer" data-mb-for="ch62-ex03">

**62.3 解。** 由推论 62.3，中心化子是与 $h$ 交换的矩阵。相同特征值对应的前两个坐标可任意混合，第三坐标与它们的交叉条目必须为零（等式逐条目为 $(h_i-h_j)a_{ij}=0$）。因此中心化子是块对角的 $M_2(\mathbb C)\oplus\mathbb C$。另外 $\sigma_t(E_{13})=2^{-it}E_{13}$、$\sigma_t(E_{31})=2^{it}E_{31}$，分别来自特征值比 $1/2,2$。对任何 $a$，由 $\sigma_t$ 为共轭星自同构及迹循环，
$$
\|\sigma_t(a)\|_2^2=\tau(h^{it}a^*a h^{-it})=\tau(a^*a)=\|a\|_2^2 .
$$

</div>

<div data-mb-solution="ch62-ex04-answer" data-mb-for="ch62-ex04">

**62.4 解。** $ab=E_{11}$，所以 $\omega(ab)=(3/2)/2=3/4$。由题设密度权重比，
$$
\sigma_{-i}(a)=3 E_{12},\qquad \sigma_i(a)=\tfrac13 E_{12}.
$$
故 $\omega(b\sigma_{-i}(a))=3\omega(E_{22})=3/4$，而 $\omega(b\sigma_i(a))=\omega(E_{22})/3=1/12$。因此 (62.4) 的符号正确；在本章采用的 $\sigma_t=h^{it}(\cdot)h^{-it}$ 约定下改成 $+i$ 一般不会保持该等式。

</div>

<div data-mb-solution="ch62-ex05-answer" data-mb-for="ch62-ex05">

**62.5 解。** 此时 $\Omega_h=\sqrt2 E_{11}$。取 $a=E_{12}$，则 $a\Omega_h=0$，但
$$
a^*\Omega_h=\sqrt2 E_{21}E_{11}=\sqrt2 E_{21}\ne0.
$$
所以 $L_a\Omega_h=0$ 并不能推出 $a=0$，该向量不是分离向量。若在零输入 $a\Omega_h=0$ 上直接按规则给 $a^*\Omega_h$，就给出非零输出；而选 $a=0$ 又给零输出。因此 $S_0$ 在这一规定域上根本不良定义，不能沿用可逆密度的构造。

</div>

## 第六十三章

<div data-mb-solution="ch63-ex01-answer" data-mb-for="ch63-ex01">

**63.1 解。** $\Phi(a)=(2+1/2)/2=5/4$，所以 $\Phi(a)^{-1}=4/5$，而 $\Phi(a^{-1})=(1/2+2)/2=5/4$，故严格大于前者。另有
$$
\Phi(\log a)=\tfrac12(\log2+\log(1/2))=0,\qquad
\log\Phi(a)=\log(5/4)>0.
$$
所以对数的 Jensen 界也严格不取等。尽管 $\Phi$ 在单位上取一，且完全正，它仍未保留对角元的逆或非线性函数演算。

</div>

<div data-mb-solution="ch63-ex02-answer" data-mb-for="ch63-ex02">

**63.2 解。** 因 $p$ 是投影，$b$ 在 $p$ 对应谱值为 $2$、在 $I-p$ 对应谱值为 $1$。故 $b^{-1}=I-p/2$、$\log b=(\log2)p$，而 $a^{-1}=I$、$\log a=0$。因此
$$
a^{-1}-b^{-1}=\tfrac12 p,\qquad \log b-\log a=(\log2)p.
$$
系数均严格正，所以两个差都是正元，且分别乘 $I-p$ 得零。在 $p$ 对应的方向上则确实严格改变。

</div>

<div data-mb-solution="ch63-ex03-answer" data-mb-for="ch63-ex03">

**63.3 解。** 逐项代入，得到
$$
\begin{aligned}
D(a\Vert b)&=\tfrac34\log(3/2)+\tfrac14\log(1/2)
=\tfrac34\log3-\log2,\\
D(b\Vert a)&=\tfrac12\log(2/3)+\tfrac12\log2
=\log2-\tfrac12\log3.
\end{aligned}
$$
两个密度不等，故由定理 63.3 两个相对熵都严格正。它们的差为 $\tfrac54\log3-2\log2=\tfrac14\log(243/256)<0$，所以相对熵不对称。

</div>

<div data-mb-solution="ch63-ex04-answer" data-mb-for="ch63-ex04">

**63.4 解。** $a$ 的两个特征值是 $3/4,1/4$，而 $E(a)=I_2/2$，因此
$$
\operatorname{Tr}(a\log a)=\tfrac34\log3-2\log2,\qquad
D(a\Vert E(a))=\tfrac34\log3-\log2.
$$
因为 $b$ 对角，
$$
D(E(a)\Vert b)
=-\log2-\tfrac12\log(2/3)-\tfrac12\log(1/3)
=\log3-\tfrac32\log2 .
$$
计算 $D(a\Vert b)$ 时，由于 $\log b$ 对角，而 $a$ 的对角元均为 $1/2$，
$$
D(a\Vert b)=\tfrac34\log3-2\log2-\tfrac12\log(2/3)-\tfrac12\log(1/3)
=\tfrac74\log3-\tfrac52\log2.
$$
前两份贡献相加正好得到最后的值。因为保留的对角元均为 $1/2$，被消除的非对角部分给出的熵增正是第一份相对熵。

</div>

<div data-mb-solution="ch63-ex05-answer" data-mb-for="ch63-ex05">

**63.5 解。** 此时 $a=b$，所以 $D(a\Vert b)=0$。但 $E(a)=I_2/2\ne a$，由定理 63.3，
$$
D(a\Vert E(a))>0,\qquad D(E(a)\Vert b)=D(E(a)\Vert a)>0.
$$
因此不能在 $b\notin N$ 时使用 (63.4) 的等式；其证明中将 $\operatorname{Tr}(a\log b)$ 换成 $\operatorname{Tr}(E(a)\log b)$ 的那一步已没有依据。这个例子没有否定把两份密度同时送入 $E$ 的相对熵比较问题：这里 $a=b$，故 $E(a)=E(b)$，两份输入和两份输出的相对熵都为零。

</div>

## 第六十四章

<div data-mb-solution="ch64-ex01-answer" data-mb-for="ch64-ex01">

**64.1 解。** 给任意 $\xi\in H$，秩一算子 $a$ 定义为 $a\eta=\xi\langle\Omega,\eta\rangle$，则 $a\Omega=\xi$，所以向量循环。因为 $\dim H\ge2$，到 $\Omega^\perp$ 的正交投影非零而消灭 $\Omega$，故不分离。由 $\mathcal B(H)$ 的交换子为 $\mathbb CI$（练习 53.5 已证明），$\Omega$ 对这个交换子分离：标量倍单位消灭非零单位向量只可能标量为零。但其循环子空间只有 $\mathbb C\Omega$，为真子空间，所以不循环，与命题 64.1 相符。

</div>

<div data-mb-solution="ch64-ex02-answer" data-mb-for="ch64-ex02">

**64.2 解。** 若 $\Omega$ 可逆，则对任意 $x$ 可取 $a=x\Omega^{-1}$，使 $a\Omega=x$，故循环；若 $a\Omega=0$ 则 $a=0$，故分离。若 $\Omega$ 不可逆，它的像是真子空间，到其正交补的投影是非零左乘算子且消灭 $\Omega$，从而不分离。此时线性映射 $a\mapsto a\Omega$ 具有非零核，由有限维性其像不是全部矩阵空间，故也不循环。在可逆情形，$x=a\Omega$ 唯一确定 $a=x\Omega^{-1}$，所以 $S_0(x)=(\Omega^{-1})^*x^*\Omega$。

</div>

<div data-mb-solution="ch64-ex03-answer" data-mb-for="ch64-ex03">

**64.3 解。** 若 $\omega$ 是迹，则 $\|S_0(a\Omega)\|^2=\omega(aa^*)=\omega(a^*a)=\|a\Omega\|^2$。反过来，若 $S_0$ 为反线性等距，对内积极化得
$$
\omega(a b^*)=\langle S_0(a\Omega),S_0(b\Omega)\rangle
=\overline{\langle a\Omega,b\Omega\rangle}
=\omega(b^*a).
$$
因为 $b^*$ 也遍历 $M$，故 $\omega$ 是迹。若 $S_0$ 只知为收缩，由它在定义域上的平方为恒等，得到 $\|x\|=\|S_0^2x\|\le\|S_0 x\|\le\|x\|$，于是等距。等距性使 $S_0$ 延拓为遍布全空间的反酉对合（原定义域稠密且值域也稠密），其闭包 $S$ 正是此延拓，因而 $\Delta=S^*S=I$。这里取伴随仍按照反线性伴随的定义。

</div>

<div data-mb-solution="ch64-ex04-answer" data-mb-for="ch64-ex04">

**64.4 解。** 对伴随定义中的每个基向量作测试，可知 $T^*$ 的作用仍是 $j$ 倍坐标，最大平方可和定义域与 $T$ 相同，故 $T$ 自伴。因此 $(Ax)_j=j^2x_j$，定义域为 $\{x:\sum_j j^4|x_j|^2<\infty\}$。$B$ 是有界对角算子，$(Bx)_j=x_j/(1+j^2)$，其像恰为 $D(A)$：因为 $(1+j^2)/j^2$ 在 $j\ge1$ 上有界且远离零。正平方根 $A^{1/2}$ 乘以 $j$，最大平方可和定义域恰为 $D(T)$。给 $x\in D(T)$，取其前 $N$ 个坐标截断 $x^{[N]}$，它属于 $D(A)$，且
$$
\|x-x^{[N]}\|^2+\|T(x-x^{[N]})\|^2
=\sum_{j>N}(1+j^2)|x_j|^2\longrightarrow0.
$$
因此 $D(A)$ 在 $T$ 的图范数下稠密。

</div>

<div data-mb-solution="ch64-ex05-answer" data-mb-for="ch64-ex05">

**64.5 解。** 若向量态忠实且 $a\Omega=0$，则 $\omega(a^*a)=\|a\Omega\|^2=0$；忠实性给 $a^*a=0$、$a=0$，所以分离。反过来，设 $\Omega$ 分离，对正元 $x$ 若 $\omega(x)=0$，则 $\|x^{1/2}\Omega\|^2=0$，故 $x^{1/2}=0$，得到 $x=0$，即态忠实。两个方向都未使用循环性。例如让 $M=\mathbb CI_H$ 且 $H$ 维数大于一，则任一单位向量分离且其态忠实，但循环子空间只有一条直线。

</div>

## 第六十五章

<div data-mb-solution="ch65-ex01-answer" data-mb-for="ch65-ex01">

**65.1 解。** 因 $\Delta E_{ij}=2^{j-i}E_{ij}$，每个 $2^k$（$k\in\mathbb Z$）都出现：可取正整数 $i,j$ 满足 $j-i=k$。若 $\lambda$ 不属于这批值，逐项看本征等式 $(2^{j-i}-\lambda)x_{ij}=0$，就迫使全部条目为零。因此这些正值为全部特征值，零不是其中之一。

然而 $\|\Delta E_{i1}\|_2=2^{1-i}\to0$，而各 $E_{i1}$ 为单位向量，故 $\Delta$ 不可能有全空间有界逆，零属于谱。若 $z\notin\{0\}\cup\{2^k:k\in\mathbb Z\}$，则这些特征值到 $z$ 的距离有正下界 $\eta$，因为它们的唯一有限聚点是零。逐项逆乘 $(2^{j-i}-z)^{-1}$ 给有界算子。同时
$$
\left|\frac{2^{j-i}}{2^{j-i}-z}\right|\le1+|z|/\eta,
$$
所以它的每个输出均满足 (65.1) 中 $D(\Delta)$ 的条件。逐项乘回验证它为 $\Delta-zI$ 的逆，因而 $z$ 在预解集中。完整谱就是 $\{0\}\cup\{2^k:k\in\mathbb Z\}$。

</div>

<div data-mb-solution="ch65-ex02-answer" data-mb-for="ch65-ex02">

**65.2 解。** 只有位置 $(1,j)$ 的系数非零，故 $\|x_\alpha\|_2^2=\sum_j2^{-2\alpha j}$，给定的所有 $\alpha>0$ 都使它属于 $K$。由 (65.1)，
$$
\sum_j\frac{d_1}{d_j}|2^{-\alpha j}|^2
=\tfrac12\sum_j 2^{(1-2\alpha)j},
\qquad
\sum_j\left(\frac{d_1}{d_j}\right)^2|2^{-\alpha j}|^2
=\tfrac14\sum_j 2^{(2-2\alpha)j}.
$$
因此 $D(S)$ 条件为 $\alpha>1/2$，$D(\Delta)$ 条件为 $\alpha>1$；两个临界指数处都是非零常数之和，故发散。取 $\alpha=3/4$ 给 $D(S)\setminus D(\Delta)$ 的向量，取 $\alpha=1/4$ 给 $K\setminus D(S)$ 的向量。

</div>

<div data-mb-solution="ch65-ex03-answer" data-mb-for="ch65-ex03">

**65.3 解。** 这些交换对互不相交，故规定的置换确为一个酉元。令 $i_k=2^{2k}$、$j_k=2^{2k+1}$、$t_k=\pi/(2^{2k}\log2)$，则 $t_k\to0$。由 $a e_{i_k}=e_{j_k}$，
$$
\sigma_{t_k}(a)e_{i_k}=(d_{j_k}/d_{i_k})^{it_k} e_{j_k}
=e^{-it_k(j_k-i_k)\log2}e_{j_k}=-e_{j_k}.
$$
所以在该单位向量上差的长度为二，给范数下界二；两算子都是酉元，三角不等式给上界二。另一方面，对固定 $\eta\in H_0$，
$$
\|u_t a u_t^*\eta-a\eta\|
\le\|a\|\|(u_t^*-I)\eta\|+\|(u_t-I)a\eta\|\to0,
$$
因为 $u_t,u_t^*$ 都强连续。故这个固定 $a$ 的模演化确实强连续而非范数连续。

</div>

<div data-mb-solution="ch65-ex04-answer" data-mb-for="ch65-ex04">

**65.4 解。** 将两个指标改写为 $r,s$，虚数单位仍记 $i$。由对角共轭，
$$
\sigma_t(E_{rs})=(d_r/d_s)^{it}E_{rs}
=2^{it(s-r)}E_{rs},\qquad
\sigma_{-i}(E_{rs})=2^{s-r}E_{rs}.
$$
令 $a=E_{rs}, b=E_{sr}$。则 $ab=E_{rr}$，故 $\omega(ab)=d_r=2^{-r}$。另一方面 $b\sigma_{-i}(a)=2^{s-r}E_{ss}$，其读数是 $2^{s-r}2^{-s}=2^{-r}$，二者一致。这里 $r,s$ 固定，复时间计算只用一个有限支撑矩阵，未使用全空间上的 $d^{-1}$。

</div>

<div data-mb-solution="ch65-ex05-answer" data-mb-for="ch65-ex05">

**65.5 解。** 对每个矩阵元，
$$
(\sigma_t(a))_{rs}=e^{it(\log d_r-\log d_s)}a_{rs}.
$$
若 $r\ne s$，则由权重互异，$\log d_r-\log d_s\ne0$，可取 $t$ 使指数不为一。固定点条件于是迫使 $a_{rs}=0$。所有非对角矩阵元为零给出对角算子。反过来，每个有界对角算子与所有对角酉 $u_t$ 交换，故确实由 $\sigma_t$ 固定。

</div>

## 第六十六章

<div data-mb-solution="ch66-ex01-answer" data-mb-for="ch66-ex01">

**66.1 解。** 当作用平凡，正则实现中 $\widetilde\pi_0(a)$ 在每个群坐标上都作用为同一个 $\pi_0(a)$。识别 $\ell^2(G,H_0)$ 为 $H_0\otimes\ell^2(G)$，两份作用分别为 $\pi_0(a)\otimes I$、$I\otimes\lambda_g$。所以有限和的算子像为 $\sum_g\pi_0(a_g)\otimes\lambda_g$。其范数闭包恰是最小张量积：$\mathcal A$ 和 $C_r^*(G)$ 的所用表示忠实，且 $\mathbb C[G]$ 在线性群算子生成的约化群代数中稠密，因此代数张量中的一般第二因子也可由有限群和逼近。规范期望在 $a\otimes\lambda_e$ 上取 $a$，在 $a\otimes\lambda_g$（$g\ne e$）上取零；这由单位群坐标的压缩直接得到。

</div>

<div data-mb-solution="ch66-ex02-answer" data-mb-for="ch66-ex02">

**66.2 解。** $E$ 是收缩，$u_g$ 是酉，所以
$$
\|a_g\|=\|E(xu_g^*)\|\le\|x u_g^*\|_r=\|x\|_r .
$$
另一方面，$\|a_g u_g\|_r=\|a_g\|$ 来自 $\mathcal A$ 的等距嵌入及乘酉不改变范数，三角不等式给上界；单项时两界相同。取平凡作用的 $\mathcal A=\mathbb C^2$、$G=\mathbb Z$，令 $p=(1,0)$、$q=(0,1)$，$x=p+q u_1$。因为两投影互补且与群酉元交换，$x^*x=xx^*=I$，故 $\|x\|_r=1$；而两个非零系数的范数和为 $2$，上界不取等。

</div>

<div data-mb-solution="ch66-ex03-answer" data-mb-for="ch66-ex03">

**66.3 解。** $\tau\circ E$ 是正的且在单位取一，故为态。给两个单项 $a u_g,b u_h$，若 $gh\ne e$，则也有 $hg\ne e$，所以交换次序后的两个乘积在 $E$ 下都为零。若 $h=g^{-1}$，则
$$
\tau(E(a u_g b u_{g^{-1}}))
=\tau(a\alpha_g(b))
=\tau(\alpha_g(b)a)
=\tau(b\alpha_{g^{-1}}(a))
=\tau(E(bu_{g^{-1}}a u_g)).
$$
中间用到了迹的循环性以及 $\alpha_{g^{-1}}$ 保迹。线性和范数连续性将等式推广到约化交叉积。若 $x\ge0$ 且 $\tau(E(x))=0$，则由 $\tau$ 忠实及 $E(x)\ge0$ 得 $E(x)=0$，再由定理 66.2 的期望忠实性得 $x=0$。

</div>

<div data-mb-solution="ch66-ex04-answer" data-mb-for="ch66-ex04">

**66.4 解。** 直接用 (66.2)，乘积中指数 $gh=k$ 的项满足 $h=g^{-1}k$，所以
$$
\widehat{xy}(k)=\sum_g a_g\alpha_g(b_{g^{-1}k}),\qquad
\widehat{x^*}(k)=\alpha_k(a_{k^{-1}}^*).
$$
若 $x$ 有限支撑而 $y$ 任意，取有限和 $y_j$ 在约化范数下趋于 $y$。由系数映射的连续性，每个 $b_h^{(j)}=\widehat{y_j}(h)$ 在 $\mathcal A$ 的范数下趋于 $\widehat y(h)$。右侧对 $g$ 只需对齐固定的有限支撑，因此可逐项取极限，得到同一公式。左侧由乘法的范数连续性和系数映射连续性取到 $\widehat{xy}(k)$。若两份支撑都无限，这个论证不再提供整个卷积和的收敛性，故不能由有限和公式直接作无穷求和。

</div>

<div data-mb-solution="ch66-ex05-answer" data-mb-for="ch66-ex05">

**66.5 解。** 在两个群坐标 $e,s$ 上，表示 $\pi_0$ 分别测试 $a$ 的第一个坐标和 $\alpha_{s^{-1}}(a)=\alpha_s(a)$ 的第一个坐标。所以
$$
\widetilde\pi_0(a)=\begin{pmatrix}a_1&0\\0&a_2\end{pmatrix},\qquad
V_s=\begin{pmatrix}0&1\\1&0\end{pmatrix}.
$$
两个坐标投影是对角矩阵单位，逐侧乘 $V_s$ 又得到两个非对角单位，所以协变像是整个 $M_2(\mathbb C)$。代数交叉积由两个 $\mathbb C^2$ 系数组成，复维数为四，因此这张实际代数表示已为双射。由定理 66.1，它是对约化范数收缩的星同态。原代数交叉积有限维故已完备，延拓后仍为单射，从而是等距星同构。最先的一次坐标取值虽不忠实，但群作用把另一个坐标也纳入了正则实现。

</div>

## 第六十七章

<div data-mb-solution="ch67-ex01-answer" data-mb-for="ch67-ex01">

**67.1 解。** 在 $\ell^2(G)$ 上让 $f\in C(G)$ 逐坐标相乘，群作用取 $\lambda_g$。$\lambda_g M_f\lambda_g^*$ 对第 $t$ 坐标乘以 $f(g^{-1}t)$，所以满足协变关系。记 $p_t$ 为单点指示函数所给的投影，则
$$
p_s\lambda_{s t^{-1}}p_t=E_{s,t},
$$
因为它只把 $\delta_t$ 送到 $\delta_s$，消灭其他基向量。故协变表示的值域是 $M_{|G|}(\mathbb C)$。代数交叉积的形式系数有 $|G|$ 个，每个系数空间维数为 $|G|$，所以总向量空间维数为 $|G|^2$，恰与目标相同；满的代数同态因此单射。有限群满足 Følner 条件（取整个群），故定理 67.1 给全与约化范数一致，所以该协变表示对约化范数收缩，并因代数单射而等距。有限维空间已经完备，得所求等距星同构。

</div>

<div data-mb-solution="ch67-ex02-answer" data-mb-for="ch67-ex02">

**67.2 解。** 平凡作用时，协变关系化成 $U_g\pi(a)=\pi(a)U_g$。由全群代数的定义，每个 $U$ 唯一延拓为 $C^*(G)$ 的含幺星表示 $\rho$。由于所有群酉元都与 $\pi(\mathcal A)$ 交换，线性和范数闭合推出 $\rho(C^*(G))$ 也与之交换。反过来，任何这样的一对交换表示限制到群酉元都给协变表示。所以同一有限和的全范数就是 $\|\sum_g a_g\otimes u_g\|_{\max}$（第二因子中的 $u_g$ 表示全群酉元），而这些有限和在最大张量积中稠密，故两完备化一致。若 $G$ 满足 Følner 条件，定理 67.1 给全与约化交叉积一致，定理 51.2 给 $C^*(G)=C_r^*(G)$；而约化交叉积按练习 66.1 就是最小张量积，所以两种表述的范数与完成后的代数一致。

</div>

<div data-mb-solution="ch67-ex03-answer" data-mb-for="ch67-ex03">

**67.3 解。** 两个整数区间交集大小为 $\max(N-|k|,0)$，所以 (67.1) 的倍率为 $\max(1-|k|/N,0)$，与作用 $\alpha$ 无关。因为 $\|a_k u_k\|_r=\|a_k\|$，有
$$
\|\psi_{F_N}\phi_{F_N}(x)-x\|_r
\le\sum_k\min(1,|k|/N)\|a_k\|
\le N^{-1}\sum_k |k|\|a_k\|.
$$
有限支撑使右侧求和有限，给固定群多项式的显式误差界。

</div>

<div data-mb-solution="ch67-ex04-answer" data-mb-for="ch67-ex04">

**67.4 解。** $C(\mathbb T)$ 是紧 Hausdorff 空间上的连续函数代数，推论 49.4 已给出有限函数值采样与连续分割权重的含幺完全正逼近，符合 (49.2)。$\mathbb Z$ 满足 Følner 条件，见练习 51.1。故由定理 67.3，此作用的约化交叉积为核。定理 67.1 给全交叉积与之相同。证明没有用到角度的有理性或无理性，所以任意角度都成立，包括恒等旋转。相比于单独讨论无理旋转的简单性或唯一迹，这里的核性条件不需要区分角度。

</div>

<div data-mb-solution="ch67-ex05-answer" data-mb-for="ch67-ex05">

**67.5 解。** 在每个项中，$u_s b_{st}u_t^*=\alpha_s(b_{st})u_{st^{-1}}$；期望只取群指数为单位的系数，而 $st^{-1}=e$ 当且仅当 $s=t$，所以
$$
E(\psi_F([b_{st}]))=\frac1{|F|}\sum_s\alpha_s(b_{ss}).
$$
对有限和 $x$，压缩 $\phi_F(x)$ 的 $(s,s)$ 条目恰为 $\alpha_{s^{-1}}(E(x))$，故每项 $\alpha_s$ 作用后均为 $E(x)$。于是 $E\psi_F\phi_F=E$ 在有限和成立，由连续性在整个代数成立。若 $F=\{s\}$，上述压缩就是一阶矩阵（即 $\mathcal A$）中的 $\alpha_{s^{-1}}(E(x))$，回程用 $u_s$ 共轭后得到 $E(x)$。所以单点窗口的整个复合就是规范条件期望，而不是原交叉积的恒等映射。

</div>

## 第六十八章

<div data-mb-solution="ch68-ex01-answer" data-mb-for="ch68-ex01">

**68.1 解。** 逐点计算，$\langle x,y\rangle(t)=t-t=0$，两份自内积均为 $1+t^2$，所以 $\|x\|=\|y\|=\sqrt2$。由于两份交叉内积全为零，自内积 $\langle x+y,x+y\rangle(t)=2+2t^2$；其上确界为 $4$，于是 $\|x+y\|=2$。这里的正交是函数恒等于零，而非某个积分等于零。

</div>

<div data-mb-solution="ch68-ex02-answer" data-mb-for="ch68-ex02">

**68.2 解。** 在标准模中 $\theta_{x,y}(z)=xy^*z$，所以第一个算子是左乘 $E_{11}E_{12}=E_{12}$，第二个是左乘 $E_{21}E_{11}=E_{21}$。两个合成分别为左乘 $E_{12}E_{21}=E_{11}$ 和 $E_{21}E_{12}=E_{22}$；它们不同。也可由秩一积公式得出，因为 $y^*u=E_{11}$，$v^*x=E_{11}$，但两个外侧列的位置不同。

</div>

<div data-mb-solution="ch68-ex03-answer" data-mb-for="ch68-ex03">

**68.3 解。** 展开内积，
$$
\langle Tx,y\rangle=x_2^* b^*y_1
=\langle x,(0,b^*y_1)\rangle.
$$
所以 $T^*(y_1,y_2)=(0,b^*y_1)$，$T^*T(x_1,x_2)=(0,b^*bx_2)$。其范数满足 $\|Tx\|=\|bx_2\|\le\|b\|\|x_2\|\le\|b\|\|x\|$，在单位列 $(0,1)$ 上则有 $\|T(0,1)\|=\|b\|$。因此 $\|T\|=\|b\|$；$b=0$ 的情形也包括在此。

</div>

<div data-mb-solution="ch68-ex04-answer" data-mb-for="ch68-ex04">

**68.4 解。** 乘法映射有范数界 $\|J_g(f)\|\le\|g\|\|f\|$。若伴随为 $R$，取 $y=1$，内积等式给出 $\bar f\bar g=\bar fR(1)$。以 $f(t)=t$ 测试，得到 $R(1)(t)=\bar g(t)$ 对 $t>0$ 成立，由连续性在 $0$ 处也成立。由于 $R(1)\in I$，必须 $g(0)=0$。反之若 $g(0)=0$，$R(y)=\bar g y$ 落在 $I$ 并且是有界右模线性映射，恒有 $\langle J_gf,y\rangle=\langle f,Ry\rangle$，这就是所求伴随。

</div>

<div data-mb-solution="ch68-ex05-answer" data-mb-for="ch68-ex05">

**68.5 解。** 若 $h\in I^\perp$，则 $\bar f h=0$ 对全部 $f\in I$ 成立。令 $f(t)=t$，得到 $h(t)=0$ 对 $t>0$ 成立，连续性给 $h(0)=0$。所以 $I^\perp=\{0\}$，但常函数 $1$ 不在 $I$，故 $I$ 为真闭子模。若可伴随正交投影 $P=P^*=P^2$ 的值域是 $I$，则任意 $x$ 满足 $(1-P)x\in I^\perp$，因为对 $y=Pz$ 有 $\langle y,(1-P)x\rangle=\langle z,P(1-P)x\rangle=0$。结果强制 $P=1$，矛盾。

</div>

## 第六十九章

<div data-mb-solution="ch69-ex01-answer" data-mb-for="ch69-ex01">

**69.1 解。** $E$ 由前 $k$ 个坐标自由、其余为零的列构成，故与 $\mathcal A^k$ 内积等距同构。角内矩阵仅左上 $k\times k$ 块可非零，故 $B\cong M_k(\mathcal A)$。由于 $e_1\in E$ 且 $e_1^*e_1=1$，右内积理想包含单位，定理 69.1 给出满性。$k=n$ 时得到全矩阵代数，结论不变。

</div>

<div data-mb-solution="ch69-ex02-answer" data-mb-for="ch69-ex02">

**69.2 解。** 令 $k_i=\operatorname{rank}p_i$。在第 $i$ 个分量，若 $p_i\ne0$，存在单位向量 $\xi$ 在其像中，故相应列模的自内积可以取 $1$；若 $p_i=0$，列模为零且内积只取零。由两分量相互独立，$I=I_1\oplus I_2$，其中 $I_i=\mathbb C$ 当 $k_i>0$，否则 $I_i=0$。所以 $p$ 满当且仅当两秩均正。分别将两个投影酉对角化，则 $B\cong M_{k_1}(\mathbb C)\oplus M_{k_2}(\mathbb C)$，约定 $M_0(\mathbb C)=0$。若其中一秩为零，即使另一投影非零，角也遗漏了一个中心分量。

</div>

<div data-mb-solution="ch69-ex03-answer" data-mb-for="ch69-ex03">

**69.3 解。** $d=\operatorname{diag}(p,1)$ 为秩 $k+1$ 的投影，故将其像选为前 $k+1$ 个正交基方向，可得 $dM_{n+1}(\mathbb C)d\cong M_{k+1}(\mathbb C)$。在此识别下 $P$ 和 $Q$ 分别秩 $k$ 和 $1$，且正交互补；由于两者都非零，在全矩阵代数内都满（任取一个非零矩阵元素，用左右矩阵单位生成所有矩阵单位）。两个角分别为 $M_k(\mathbb C)$ 和 $\mathbb C$，非对角块为列空间 $\mathbb C^k$ 及其共轭行空间。

</div>

<div data-mb-solution="ch69-ex04-answer" data-mb-for="ch69-ex04">

**69.4 解。** $p(t)$ 是有限维正交投影，其普通矩阵迹等于秩。迹作为矩阵元素的线性组合随 $t$ 连续，而秩为整数值，所以在连通区间 $[0,1]$ 上恒为某个 $k\in\{0,\ldots,n\}$。若 $p\ne0$ 则 $k>0$。由定理 69.1 的证明，右内积理想含各个 $p_{ii}$，所以含函数 $\sum_i p_{ii}(t)=k$，乘以常数 $1/k$ 即含单位。因此 $p$ 满。而零投影生成零理想，不满。

</div>

<div data-mb-solution="ch69-ex05-answer" data-mb-for="ch69-ex05">

**69.5 解。** 若有保持内积且满射的模映射 $T:E_p\to E_q$，正定性给出单射，范数保持给出有界性；其逆同样有界且右模线性。任取 $y\in E_q$，用 $y=Tz$ 得 $\langle Tx,y\rangle=\langle x,T^{-1}y\rangle$，故其伴随为逆。扩展到标准列模的映射 $\widetilde T(x)=T(px)$，其伴随为 $\widetilde T^*(y)=T^{-1}(qy)$，因为投影 $p,q$ 各自自伴。逐坐标用标准列测试，$\widetilde T$ 由矩形矩阵 $v$ 左乘实现，伴随对应 $v^*$。两个合成在标准列模上恰为 $p,q$ 的作用，故 $v^*v=p$、$vv^*=q$。

反之若矩形矩阵满足这两个等式，则 $v=vp=qv$：例如 $(v-vp)^*(v-vp)=(1-p)p(1-p)=0$，所以 $v=vp$，从 $vv^*v=vp$ 得 $qv=v$。于是 $x\mapsto vx$ 把 $E_p$ 映入 $E_q$，且 $\langle vx,vy\rangle=x^*py=x^*y$。对 $z\in E_q$，$v^*z$ 落在 $E_p$ 并满足 $vv^*z=z$，所以该映射满射。即使一个投影为零，等式也迫使 $v=0$、另一投影为零，因此零模情形也成立。

</div>

## 第七十章

<div data-mb-solution="ch70-ex01-answer" data-mb-for="ch70-ex01">

**70.1 解。** $x_j^*x_j=4^{-j}1$，故平方和为 $(\sum_{j\ge1}4^{-j})1=\frac13 1$，在范数下收敛。于是 $\|x\|=1/\sqrt3$。尾段正平方和为
$$
\sum_{j>N}4^{-j}1=\frac{4^{-N}}{3}1,
$$
所以 $\|x-P_Nx\|=2^{-N}/\sqrt3$。

</div>

<div data-mb-solution="ch70-ex02-answer" data-mb-for="ch70-ex02">

**70.2 解。** 第一个对角列随 $j$ 递减到零，最大值是 $j=1$ 给出的 $1/2$，故 $\|D_b\|=1/2$。截断后的误差范数为 $\sup_{j>N}(1+j)^{-1}=1/(N+2)$，因此模紧。第二个对角列的每项范数都是 $1$，对角算子范数和每次截断误差范数都为 $1$，故不模紧。交替号并不能提供范数变小的尾段。

</div>

<div data-mb-solution="ch70-ex03-answer" data-mb-for="ch70-ex03">

**70.3 解。** 约定 $P_0=0$。逐坐标计算 $P_NS P_N=S P_{N-1}$，因此 $S-P_NS P_N=S(1-P_{N-1})$。由于 $S$ 为等距算子，范数为 $\|1-P_{N-1}\|=1$（可在 $e_N$ 上取得），任意有限截断都不能给出小于一的范数误差。不过，对固定 $x$ 的误差范数为 $\|(1-P_{N-1})x\|\to0$，故确实逐向量收敛。

</div>

<div data-mb-solution="ch70-ex04-answer" data-mb-for="ch70-ex04">

**70.4 解。** $F_{ij}(a)$ 将 $x$ 的第 $j$ 个坐标左乘 $a$ 放到第 $i$ 位，其余坐标为零。因而其伴随为 $F_{ji}(a^*)$；两个矩阵作用先后合成时，只有 $k=j$ 才保留坐标，结果为 $F_{i\ell}(ab)$，否则为零。又 $\|F_{ij}(a)x\|=\|ax_j\|\le\|a\|\|x\|$，而在 $e_j$ 上等号成立，所以 $\|F_{ij}(a)\|=\|a\|$，包括 $a=0$。

</div>

<div data-mb-solution="ch70-ex05-answer" data-mb-for="ch70-ex05">

**70.5 解。** 该形式矩阵在有限支撑列上的值为 $(\sum_j x_j,0,\ldots)$，因而每个有限支撑输入都合法。令 $x^{(N)}$ 的前 $N$ 个坐标均为 $N^{-1/2}1$，其余为零。其平方和恰为 $1$，所以 $\|x^{(N)}\|=1$，矩阵作用的输出只有首坐标 $\sqrt N\,1$，范数为 $\sqrt N$。没有统一的有限算子范数界，故不可能存在有界延拓。元素逐项有界不是无限矩阵定义有界模算子的充分条件。

</div>

## 第七十一章

<div data-mb-solution="ch71-ex01-answer" data-mb-for="ch71-ex01">

**71.1 解。** 第六十八章给出上界 $\|\theta_{x,x}\|\le\|x\|^2$。设 $x\ne0$ 并令 $a=\langle x,x\rangle$。因为 $\theta_{x,x}x=xa$，有
$$
\|\theta_{x,x}x\|^2=\|a^*aa\|=\|a^3\|=\|a\|^3=\|x\|^6.
$$
其中正元素的幂范数等式由连续函数演算得到。因此 $\|\theta_{x,x}\|\ge\|\theta_{x,x}x\|/\|x\|=\|x\|^2$。若 $x=0$，两个范数均为零。

</div>

<div data-mb-solution="ch71-ex02-answer" data-mb-for="ch71-ex02">

**71.2 解。** 若 $u$ 为 $K$ 的单位，则 $(1_E-u)K=0$，命题 71.1 给出 $u=1_E$。反之 $1_E\in K$ 时当然是该理想的单位；又 $K$ 是 $L$ 的双边理想，若含 $1_E$，每个 $T=T1_E$ 都属于 $K$，故 $K=L$。若 $K=L$，它自然含单位。这些条件在 $\mathcal A^n$（$n\ge1$）中全成立，因为 $1_E=\sum_{j=1}^n\theta_{e_j,e_j}$；在 $H_{\mathcal A}$ 中全不成立，因为恒等算子的截断误差恒为一。

</div>

<div data-mb-solution="ch71-ex03-answer" data-mb-for="ch71-ex03">

**71.3 解。** $\|P_NTP_N\|\le\|T\|$，所以这是一列统一有界的算子。对任意 $x$，
$$
\|P_NTP_Nx-Tx\|
\le\|T\|\|P_Nx-x\|+\|P_NTx-Tx\|\longrightarrow0.
$$
因为 $(P_NTP_N)^*=P_NT^*P_N$，同一估计适用于伴随。定理 71.3 给出严格收敛。若 $T=1_E$，截断为 $P_N$，且 $\|P_N-1_E\|=1$，不在算子范数下收敛。

</div>

<div data-mb-solution="ch71-ex04-answer" data-mb-for="ch71-ex04">

**71.4 解。** 由定理 71.3，原两网及其伴随逐向量收敛。令 $M=\sup_\lambda\|T_\lambda\|$，则
$$
\|(T_\lambda U_\lambda-TU)x\|
\le M\|(U_\lambda-U)x\|+\|(T_\lambda-T)Ux\|\to0.
$$
伴随的积是 $U_\lambda^*T_\lambda^*$；令 $N=\sup_\lambda\|U_\lambda\|$，类似地，
$$
\|(U_\lambda^*T_\lambda^*-U^*T^*)x\|
\le N\|(T_\lambda^*-T^*)x\|+\|(U_\lambda^*-U^*)T^*x\|\to0.
$$
两乘积网范数有界（不超过 $MN$），再应用定理 71.3 即得严格收敛。

</div>

<div data-mb-solution="ch71-ex05-answer" data-mb-for="ch71-ex05">

**71.5 解。** $\|S^{*N}x\|^2=\|\sum_{j>N} x_j^*x_j\|\to0$，由标准列模定义成立。取 $p=\theta_{e_1,e_1}\in K$。$pS^{*N}$ 的范数至多一，然而 $pS^{*N}e_{N+1}=e_1$，所以 $\|pS^{*N}\|=1$，不能严格趋零。也可从 $\|S^Nx\|=\|x\|$ 知伴随没有逐向量趋零，与定理 71.3 一致。

</div>

## 第七十二章

<div data-mb-solution="ch72-ex01-answer" data-mb-for="ch72-ex01">

**72.1 解。** $Ta=(c_i a_i)_{1\le i\le m}$。直接比较内积得 $T^*x=(c_1x_1,\ldots,c_mx_m,0,\ldots)$，从而 $hx=(c_i^2 x_i)_{1\le i\le m}$。设 $M=\max_i c_i$，由正元素序，
$$
\|Ta\|^2=\left\|\sum_{i=1}^m c_i^2 a_i^*a_i\right\|
\le M^2\left\|\sum_{i\ge1} a_i^*a_i\right\|.
$$
在达到最大 $c_i$ 的单位列上得到等号，所以 $\|T\|=M$。每个 $x\in E$ 都可取前 $m$ 坐标 $a_i=c_i^{-1}x_i$、以后全零的列作原像，故满射；同样 $h$ 也可逐坐标逆转。正数条件不可删，若某个 $c_i=0$ 就无法覆盖该坐标。

</div>

<div data-mb-solution="ch72-ex02-answer" data-mb-for="ch72-ex02">

**72.2 解。** 因 $(t-\varepsilon)^2\ge0$，有 $(t+\varepsilon)^2\ge4t\varepsilon$。所以 $\varepsilon^2t/(t+\varepsilon)^2\le\varepsilon/4$，而在 $t=\varepsilon$ 等号成立。在一维空间取 $T$ 为乘 $\sqrt{\varepsilon}$ 的算子，于是 $h=TT^*=\varepsilon1$，$R_\varepsilon=\frac12 1$，故 $\|R_\varepsilon T\|^2=\varepsilon/4$。若还要求 $T$ 为收缩，这个例子适用于 $0<\varepsilon\le1$；任意 $\varepsilon>0$ 的标量极值对一般有界 $T$ 成立。

</div>

<div data-mb-solution="ch72-ex03-answer" data-mb-for="ch72-ex03">

**72.3 解。** 对任意 $f\in I$，函数 $g_\varepsilon(t)=f(t)/(t+\varepsilon)$ 连续，且
$$
f(t)-z(t)g_\varepsilon(t)=\frac{\varepsilon}{t+\varepsilon}f(t).
$$
给定 $\delta>0$，由 $f(0)=0$ 取 $s>0$ 使 $t\le s$ 时 $|f(t)|<\delta$；而在 $t\ge s$ 的区间上误差至多 $\varepsilon\|f\|/s$。所以当 $\varepsilon\to0$，$zg_\varepsilon$ 在一致范数下逼近 $f$。另一方面 $\sqrt t$ 属于 $I$，却不能写作 $tg$ 且 $g$ 连续，因为在 $t>0$ 必须 $g(t)=1/\sqrt t$，在零点附近无界。因此一个生成向量指的是其右倍数的闭线性张成，而非代数线性张成。

</div>

<div data-mb-solution="ch72-ex04-answer" data-mb-for="ch72-ex04">

**72.4 解。** $f_n$ 的第 $j$ 个对角项为 $\frac{4^{-j}}{4^{-j}+1/n}1=\frac{n}{n+4^j}1$。固定 $n$ 后它随 $j\to\infty$ 趋零，故由命题 70.3 模紧。$1-f_n$ 的对角系数为 $4^j/(n+4^j)$；上确界为 $1$，所以误差范数恒为一。但每个固定 $j$ 上，$n/(n+4^j)\to1$。在有限支撑列上因此逐向量收敛到单位，且 $\|f_n\|\le1$，故由稠密性推广到任意标准列。$f_n$ 自伴，定理 71.3 则给出严格收敛到单位，即模紧代数的两侧范数逼近单位。

</div>

<div data-mb-solution="ch72-ex05-answer" data-mb-for="ch72-ex05">

**72.5 解。** 对 $x\in\ell^2(J)$，平方和按有限子集之和的上确界定义。对任意 $k\ge1$，集合 $J_k=\{j:|x_j|\ge1/k\}$ 必有限；否则任取其中 $m$ 个坐标，它们平方和至少 $m/k^2$，无法被一个有限数控制。每个非零坐标都属于某个 $J_k$，所以支撑为可数集。若存在可数生成向量族，其支撑的并仍可数，选 $j_0$ 在该并之外。所有生成向量的有限线性组合在 $j_0$ 坐标为零，闭张成也如此（坐标泛函连续），但单位列 $e_{j_0}$ 在该坐标为一。矛盾。于是模不可数生成，定理 72.2 推出模紧代数没有序列逼近单位；这并不排除以有限子集作指标的逼近单位网。

</div>

## 第七十三章

<div data-mb-solution="ch73-ex01-answer" data-mb-for="ch73-ex01">

**73.1 解。** 有 $T^*x=(rx,0,\ldots)$，$h=r^2 1_E$、$q=(1-r^2)1_E$。所以第 $j+1$ 行是
$$
(Vx)_{j+1}=(r(1-r^2)^{j/2}x,0,\ldots),\qquad j=0,1,\ldots .
$$
两这样的列的内积为
$$
\sum_{j=0}^\infty r^2(1-r^2)^j x^*y=x^*y,
$$
因为几何级数的和为 $1/r^2$，乘以 $r^2$ 恰为 $1$。当 $r=1$ 时，仅第一行非零，零次幂取单位，这一等式仍成立。

</div>

<div data-mb-solution="ch73-ex02-answer" data-mb-for="ch73-ex02">

**73.2 解。** $h$ 第 $j$ 个系数为 $4^{-j}$，故 $q^N$ 的系数为 $(1-4^{-j})^N$。对每个固定 $j$ 它趋零，所以在有限支撑列上逐向量趋零，又所有 $q^N$ 的范数不超过 $1$，稠密性给出对任意 $x$ 的结论。固定 $N$ 后，令 $j\to\infty$ 则 $(1-4^{-j})^N\to1$，故其范数上确界为一。由于有限行分析算子满足 $1-V_N^*V_N=q^N$，误差在每个向量上趋零，但算子范数恒为一。完整的 $V$ 保持内积并不意味着其有限行统一逼近等距条件。

</div>

<div data-mb-solution="ch73-ex03-answer" data-mb-for="ch73-ex03">

**73.3 解。** $\langle Vx,Vx\rangle=\langle x,V^*Vx\rangle=\langle x,x\rangle$，故 $V$ 是等距映射，其像因 $E$ 完备而闭。若 $z$ 正交于 $VE$，则 $\langle x,V^*z\rangle=\langle Vx,z\rangle=0$ 对每个 $x$ 成立，取 $x=V^*z$ 得 $V^*z=0$。反之若 $V^*z=0$，同一式表明正交。$P=VV^*$ 为自伴投影，故
$$
z=VV^*z+(1-VV^*)z,
$$
第一项属于 $VE$，第二项因 $V^*(1-VV^*)=0$ 属于 $\ker V^*$。两分量正交且分解唯一。

</div>

<div data-mb-solution="ch73-ex04-answer" data-mb-for="ch73-ex04">

**73.4 解。** 定义
$$
W((a_1,\ldots,a_m),(b_1,b_2,\ldots))
=(a_1,\ldots,a_m,b_1,b_2,\ldots).
$$
有限个坐标添到位于标准列模的序列前，不改变其尾段收敛性，故良定义。其逆是从目标列中拆出前 $m$ 个坐标和剩余无限列。两边内积都是前 $m$ 个坐标的有限和加上无穷尾段内积，所以保持内积；拆分的逆同理，因而为酉模同构。

</div>

<div data-mb-solution="ch73-ex05-answer" data-mb-for="ch73-ex05">

**73.5 解。** $\langle \eta_i,x\rangle=x/\sqrt2$，因此
$$
\sum_{i=1}^2\langle x,\eta_i\rangle\langle\eta_i,y\rangle=x^*y,\qquad
\sum_{i=1}^2\eta_i\langle\eta_i,x\rangle=x.
$$
但 $\langle\eta_1,\eta_2\rangle=1/2$ 倍单位，不为零。分析算子 $Vx=(x/\sqrt2,x/\sqrt2)$，其伴随 $V^*(u,v)=(u+v)/\sqrt2$。对应像投影为
$$
VV^*(u,v)=\tfrac12(u+v,u+v),\qquad
VV^*=\tfrac12\begin{pmatrix}1&1\\1&1\end{pmatrix},
$$
矩阵里的 $1$ 是 $\mathcal A$ 的单位。这是一个正交投影，但框架向量不正交。

</div>

## 第七十四章

<div data-mb-solution="ch74-ex01-answer" data-mb-for="ch74-ex01">

**74.1 解。** $T(a,b)=a+2b$，$T^*y=(y,2y)$。因此 $h=TT^*=5\cdot1_E$，$Vy=(y,2y)/\sqrt5$，其像投影为
$$
p=T^*h^{-1}T=\frac15
\begin{pmatrix}1&2\\2&4\end{pmatrix},
$$
各标量乘 $\mathcal A$ 的单位。有限框架是 $\eta_1=1/\sqrt5$、$\eta_2=2/\sqrt5$（也乘单位），两份秩一算子在标准模上分别是左乘 $1/5$ 与 $4/5$，其和为单位。

</div>

<div data-mb-solution="ch74-ex02-answer" data-mb-for="ch74-ex02">

**74.2 解。** 令 $S=\sum_i\theta_{u_i,v_i}$。由 Neumann 级数，
$$
S^{-1}=\sum_{k=0}^\infty(1_E-S)^k,\qquad
\|S^{-1}\|\le(1-\delta)^{-1}.
$$
所以 $x=SS^{-1}x=\sum_i u_i a_i$，其中 $a_i=\langle v_i,S^{-1}x\rangle$。由模 Cauchy–Schwarz 不等式，
$$
\|a_i\|\le\|v_i\|\|S^{-1}x\|\le\frac{\|v_i\|\|x\|}{1-\delta}.
$$
同一有限向量族对所有 $x$ 都给出代数表示，且系数由有界右模线性方式选出。

</div>

<div data-mb-solution="ch74-ex03-answer" data-mb-for="ch74-ex03">

**74.3 解。** 秩一算子 $\theta_{u,v}f=u\bar v f$，$u,v\in I$。任意有限和是乘以 $g=\sum_i u_i\bar v_i\in I$。对固定 $t>0$，可选 $f\in I$ 满足 $\|f\|=1,f(t)=1$，例如 $f(s)=\min(s/t,1)$。因此 $\|1_E-M_g\|\ge |1-g(t)|$ 对所有 $t>0$ 成立。令 $t\downarrow0$，由于 $g(0)=0$ 且连续，得到 $\|1_E-M_g\|\ge1$。故恒等算子不在有限秩一和的范数闭包中，不是模紧算子。命题 74.2 推出 $I$ 不代数有限生成，这与练习 72.3 的单向量稠密生成不矛盾。

</div>

<div data-mb-solution="ch74-ex04-answer" data-mb-for="ch74-ex04">

**74.4 解。** 对 $x\in p\mathcal A^n$，$\langle pe_i,x\rangle=e_i^*px=e_i^*x=x_i$。于是
$$
\sum_{i=1}^n pe_i\langle pe_i,x\rangle
=\sum_i pe_i x_i=px=x.
$$
故 $\sum_i\theta_{pe_i,pe_i}=1_E$。分析算子把 $x$ 送到坐标列 $(x_i)_i$，正是 $E$ 到 $\mathcal A^n$ 的包含；其伴随把任意列 $y$ 送到 $py$，所以像投影为 $p$。

</div>

<div data-mb-solution="ch74-ex05-answer" data-mb-for="ch74-ex05">

**74.5 解。** $b$ 行列式为 $2$，所以左乘 $b$ 有左乘 $b^{-1}$ 作逆，且右模线性。但单位 $1$ 的范数为一，$b$ 的算子范数至少为 $\|b(1,0)^{\mathsf T}\|_2=2$，故 $J$ 非等距。$b^*b$ 正可逆，令 $c=(b^*b)^{-1/2}$，则 $u=bc$ 是可逆矩阵且
$$
u^*u=c b^*b c=1.
$$
因 $u$ 可逆，$u^*=u^{-1}$，故 $uu^*=1$。因此左乘 $u$ 保持代数值内积：$(ux)^*(uy)=x^*y$，并且满射，即为所求酉模同构。

</div>

## 第七十五章

<div data-mb-solution="ch75-ex01-answer" data-mb-for="ch75-ex01">

**75.1 解。** $u_j^*u_j=E_{j1}(1)E_{1j}(1)=E_{jj}(1)$，所以 $u^*u=\sum_j E_{jj}(1)=1_C$。第 $(i,j)$ 块为
$$
(uu^*)_{ij}=E_{1i}(1)E_{j1}(1)=\delta_{ij}p.
$$
所以 $uu^*=P_n$，此时单位恰与 $n$ 个 $p$ 的直和等价，而不仅仅是次等价。定理 75.2 的反向也说明 $p$ 满。

</div>

<div data-mb-solution="ch75-ex02-answer" data-mb-for="ch75-ex02">

**75.2 解。** $M_n(C)\cong M_n(\mathbb C)\oplus M_n(\mathbb C)$。投影稳定等价由两个分量的矩阵秩分别决定：必要性由部分等距保持秩，充分性由补零后每个分量的酉对角化。因此 $V(C)\cong\mathbb N_0^2$（加法逐分量）。角 $pCp\cong\mathbb C$，故 $V(pCp)\cong\mathbb N_0$，包含映射为 $r\mapsto(r,0)$。它单射但不能覆盖 $(0,1)$，恰好反映了 $p$ 只生成第一个中心分量。

</div>

<div data-mb-solution="ch75-ex03-answer" data-mb-for="ch75-ex03">

**75.3 解。** $M_m(C)\cong M_{mn}(\mathbb C)$，秩分类稳定投影等价，且任意非负整数为某个足够大的矩阵中的投影秩，所以 $V(C)\cong\mathbb N_0$。$pCp\cong M_k(\mathbb C)$，由同理得到 $V(pCp)\cong\mathbb N_0$。将内角投影包含到外层矩阵后，其像仍作用于同一个秩维子空间，秩不变，因此包含在秩坐标下就是恒等映射。群完备化均为 $\mathbb Z$，映射仍为恒等，正部分均为 $\mathbb N_0$。两个单位类分别是 $k$ 和 $n$，仅在 $k=n$ 时相等。

</div>

<div data-mb-solution="ch75-ex04-answer" data-mb-for="ch75-ex04">

**75.4 解。** 定义 $\tau_s(a)=\sum_{i=1}^s\tau(a_{ii})$，这是非归一化扩张。由矩形矩阵乘积，
$$
\begin{aligned}
\tau_n(v^*v)&=\sum_{i=1}^n\sum_{j=1}^m\tau(v_{ji}^*v_{ji})\\
&=\sum_{j=1}^m\sum_{i=1}^n\tau(v_{ji}v_{ji}^*)=\tau_m(vv^*).
\end{aligned}
$$
中间一步用迹性质。补零不改变扩张值，块直和时迹相加，所以 $[p]\mapsto\tau_n(p)$ 定义 $V(C)$ 到非负实数加法幺半群的映射。形式差 $[p]-[q]$ 取值 $\tau(p)-\tau(q)$（按投影大小选相应扩张）在群完备化中良定义：若两个差经加同一稳定类交叉相等，则相加后的迹等式中共同类的迹可在实数中消去。因而得群同态 $K_0(C)\to\mathbb R$。

</div>

<div data-mb-solution="ch75-ex05-answer" data-mb-for="ch75-ex05">

**75.5 解。** $u^*u=E_{11}+E_{22}=1$。计算，
$$
uq=\binom{E_{11}E_{22}}{E_{12}E_{22}}=\binom{0}{E_{12}},
\qquad
uqu^*=\begin{pmatrix}0&0\\0&E_{12}E_{21}\end{pmatrix}
=\begin{pmatrix}0&0\\0&E_{11}\end{pmatrix}.
$$
它的所有块都属于 $pCp$，并显然是投影。矩形见证 $v=uq$ 满足 $v^*v=E_{21}E_{12}=q$、$vv^*=uqu^*$，故二者补零后稳定等价。这个计算具体展示了角虽为秩一，放大后却能表示外层另一个秩一坐标上的投影。

</div>

## 第七十六章

<div data-mb-solution="ch76-ex01-answer" data-mb-for="ch76-ex01">

**76.1 解。** 沿用旋转矩阵 $R_t$，令
$$
W_t=\operatorname{diag}(u,1_m)R_t\operatorname{diag}(u^*,1_m)R_t^*,
\qquad 0\le t\le\pi/2 .
$$
所有因子都酉且范数连续，故这是一条酉路径。$W_0=\operatorname{diag}(uu^*,1_m)=1_{2m}$，而 $W_{\pi/2}=\operatorname{diag}(u,u^*)$。整个构造不需要 $u$ 自己到单位有路径；正是增加互逆块，才得到稳定类相消。

</div>

<div data-mb-solution="ch76-ex02-answer" data-mb-for="ch76-ex02">

**76.2 解。** 距离为 $|1-(-1)|=2$，取 $t\mapsto e^{i\pi t}$，$0\le t\le1$，可沿单位圆连接两端。命题 76.3 在距离小于二时保证去掉 $-1$ 的主辐角支可用；这里条件不满足，但仍可在点 $-1$ 单独选择辐角 $\pi$，路径依然存在。充分条件不等于必要条件。

</div>

<div data-mb-solution="ch76-ex03-answer" data-mb-for="ch76-ex03">

**76.3 解。** 对任意 $m\ge1$，$M_m(C)\cong M_{md}(\mathbb C)$。每个酉元 $u$ 都由复有限维正规矩阵的谱定理写为 $a\,\operatorname{diag}(e^{i\theta_1},\ldots,e^{i\theta_{md}})a^*$，其中 $a$ 酉、$\theta_i\in\mathbb R$。于是
$$
u_t=a\,\operatorname{diag}(e^{it\theta_1},\ldots,e^{it\theta_{md}})a^*
$$
是从单位到 $u$ 的范数连续酉路径。所以每个矩阵大小下的酉元都与单位同伦，无需进一步稳定化，故 $K_1(C)=0$。

</div>

<div data-mb-solution="ch76-ex04-answer" data-mb-for="ch76-ex04">

**76.4 解。** $a^*a(s)=(1+s)^2$，为严格正连续函数。故
$$
F(a,t)(s)=(1+s)^{1-t}e^{i\pi s}
$$
全程可逆，由 $t=0$ 的 $a$ 到 $t=1$ 的酉函数 $u(s)=e^{i\pi s}$。随后令 $u_t(s)=e^{i(1-t)\pi s}$，$0\le t\le1$，即从 $u$ 连接到恒等函数 $1$。两条路径对 $s,t$ 都连续，紧区间上的一致连续性保证它们也对函数的一致范数连续。

</div>

<div data-mb-solution="ch76-ex05-answer" data-mb-for="ch76-ex05">

**76.5 解。** 若 $[z]=0$，则某个有限大小的 $\operatorname{diag}(z,1,\ldots,1)$ 与单位矩阵有酉元路径。逐点取行列式会得到圆周上单位复数值函数的一条同伦，因为行列式是矩阵元素的有限多项式。稳定化的单位块行列式为一，故初端的行列式仍是圆周坐标函数 $z$，绕数为一；终端恒等函数绕数为零。绕数在这种同伦下不变，故矛盾。由此 $[z]\ne0$，即使允许增加任意多个单位块，行列式检测也不会消失。

</div>

## 第七十七章

<div data-mb-solution="ch77-ex01-answer" data-mb-for="ch77-ex01">

**77.1 解。** $s^*s=E_{11}(1)=p_0$、$ss^*=E_{22}(1)=q_0$。第一角里的酉元是 $v=E_{11}(w)$，其外层单位补足为 $\operatorname{diag}(w,1)$。转移后 $svs^*=E_{22}(w)$，补足为 $\operatorname{diag}(1,w)$。命题 77.1 给出二者在 $K_1(C)$ 中相等，即使 $w$ 在 $\mathcal A$ 的酉群中不能连接到单位。

</div>

<div data-mb-solution="ch77-ex02-answer" data-mb-for="ch77-ex02">

**77.2 解。** $s^*s=1_C$、$ss^*=\operatorname{diag}(1,0,0)$，并且 $sws^*=\operatorname{diag}(w,0,0)$。所以
$$
sws^*+1_3-ss^*=\operatorname{diag}(w,1,1).
$$
这正是给酉元 $w$ 补两个单位块，定义上与 $w$ 具有相同的稳定类。这里不需要构造另外的路径；对齐大小后两代表已逐项相等。

</div>

<div data-mb-solution="ch77-ex03-answer" data-mb-for="ch77-ex03">

**77.3 解。** 由矩阵单位乘法，
$$
u^*u=E_{11}(1)+E_{22}(1)=1_C,\qquad
uu^*=\operatorname{diag}(p,p)=P_2.
$$
所以 $\Phi_1(x)=u x u^*$，没有额外的互补项。若 $x=(x_{ij})_{i,j=1}^2$，则第 $(i,j)$ 块是
$$
E_{1i}(1)x E_{j1}(1)=E_{11}(x_{ij}).
$$
识别 $pCp$ 中的 $E_{11}(a)$ 与 $a\in\mathcal A$ 后，$\Phi_1(x)$ 就是矩阵 $x$ 本身。这说明此满角逆映射在酉元层面恰为重新分块，而非某种依赖路径选择的操作。

</div>

<div data-mb-solution="ch77-ex04-answer" data-mb-for="ch77-ex04">

**77.4 解。** 逐矩阵有 $M_m(A_1\oplus A_2)\cong M_m(A_1)\oplus M_m(A_2)$，酉元、范数连续路径和块直和都分量化，所以存在加法映射到两个 $K_1$ 的直和。给两个类选代表 $u_i\in U_{m_i}(A_i)$，通过补单位令它们处在共同大小 $m$，就能用一对酉矩阵作为 $A_1\oplus A_2$ 的酉元代表，证明满射。若两个这样的代表对在每个分量稳定等价，分别有某个大小下的酉路径，把两份路径都补单位到共同更大大小即可组成一条直和路径。因而原来两个类已相等，证明单射。

</div>

<div data-mb-solution="ch77-ex05-answer" data-mb-for="ch77-ex05">

**77.5 解。** 角 $pCp\cong C(\mathbb T)$，任意角内酉矩阵对应第一分量的 $v$，补外层互补单位后为 $(v,1_m)$。故在直和识别下，$\iota_*:[v]\mapsto([v],0)$。两分量酉元 $(1,z)$（$z(\zeta)=\zeta$）对应 $(0,[z])$，第二分量由练习 76.5 非零，所以不在该像中。$p$ 位于第一中心分量，生成的双边理想为 $C(\mathbb T)\oplus0$，确实非满。

</div>

## 第七十八章

<div data-mb-solution="ch78-ex01-answer" data-mb-for="ch78-ex01">

**78.1 解。** 令 $E=\overline{b^{1/2}F}$，这是闭右子模，令 $\pi(\lambda)y=\lambda y$。定义 $V:F\to E$ 为 $Vx=b^{1/2}x$；它有界，伴随 $V^*:E\to F$ 是 $b^{1/2}$ 在 $E$ 上的限制，因为 $\langle b^{1/2}x,y\rangle=\langle x,b^{1/2}y\rangle$。故 $V^*\pi(\lambda)V=\lambda b$，由定理 78.2 的反向结论完全正。$VF$ 在 $E$ 中稠密，所以这是最小扩张。它也与张量构造一致：$\lambda\otimes x\mapsto\lambda b^{1/2}x$ 保持所定义的半内积，零范数商后等距延拓到 $E$，并且像稠密。$b=0$ 时 $E=0$。

</div>

<div data-mb-solution="ch78-ex02-answer" data-mb-for="ch78-ex02">

**78.2 解。** 取 $E=\mathcal A$、$\xi=1$、$\pi(a)x=ax$，右内积为 $\langle x,y\rangle=x^*y$。左乘的伴随为左乘 $a^*$，所以 $\pi$ 是含幺星表示；$\langle\xi,\pi(a)\xi\rangle=a$。其循环张成包含每个 $\pi(a)\xi=a$，故最小。定理 78.3 证明它与张量构造所得最小模酉同构。

</div>

<div data-mb-solution="ch78-ex03-answer" data-mb-for="ch78-ex03">

**78.3 解。** 令 $E=\mathbb C^2$，$\pi(a)=a$ 的标准矩阵表示，$V:\mathbb C\to E$ 为 $V(\lambda)=\lambda e_1$。其伴随为 $V^*x=\langle e_1,x\rangle$。于是 $\Phi(a)=V^*aV$，完全正由定理 78.2 的反向结论成立。任意 $x\in\mathbb C^2$ 都是某张矩阵 $a$ 的第一列，故 $x=a e_1$，循环空间就是全部 $\mathbb C^2$，此扩张最小，循环压缩向量正为 $e_1$。

</div>

<div data-mb-solution="ch78-ex04-answer" data-mb-for="ch78-ex04">

**78.4 解。** 若 $a\ge0$，可写 $a=c^*c$，其转置为 $c^{\mathsf T}\bar c=(\bar c)^*\bar c\ge0$，所以转置为正映射。取块矩阵 $X=(E_{ij})_{i,j=1}^2$，其中 $E_{ij}=e_ie_j^*$。这是向量 $\Omega=e_1\otimes e_1+e_2\otimes e_2$ 的外积 $\Omega\Omega^*$，故正。逐块转置变成 $Y=(E_{ji})_{i,j}$，它作用为交换两个 $\mathbb C^2$ 张量因子的翻转算子。因此 $y=(e_1\otimes e_2-e_2\otimes e_1)/\sqrt2$ 满足 $Yy=-y$，从而 $Y$ 非正，转置不是完全正。定理 78.2 的任意压缩都完全正，故该转置不能拥有那样的扩张；其构造半内积的矩阵正性关键步骤失败。

</div>

<div data-mb-solution="ch78-ex05-answer" data-mb-for="ch78-ex05">

**78.5 解。** 令 $E=\bigoplus_j E_j$，$\pi(a)=\operatorname{diag}(\pi_j(a))$，$Vx=(V_jx)_j$，其伴随为 $V^*(y_j)=\sum_jV_j^*y_j$。有限直和使这些映射都有界，且逐项计算给
$$
V^*\pi(a)V=\sum_j V_j^*\pi_j(a)V_j.
$$
因此这是完全正映射的一个扩张，未必最小。定理 78.2 的范数结论（或直接代入 $1$ 及压缩范数上界）给出 $\|\Phi\|=\|\Phi(1)\|=\|\sum_jV_j^*V_j\|$。各项为正，和的范数不必等于各范数之和。

</div>

## 第七十九章

<div data-mb-solution="ch79-ex01-answer" data-mb-for="ch79-ex01">

**79.1 解。** 标准模 $B$ 的内积为 $b^*b'$。对纯张量，定义 $W(b\otimes y)=\sigma(b)y$，它尊重平衡关系，因为 $\sigma(bb')y=\sigma(b)\sigma(b')y$。并且
$$
\langle\sigma(b)y,\sigma(b')y'\rangle_C
=\langle y,\sigma(b^*b')y'\rangle_C.
$$
所以对有限和也保持半内积，经过零范数商延拓为等距模映射。$\sigma$ 含幺，$W(1\otimes y)=y$，故满射，因而酉同构。其逆为 $y\mapsto1\otimes y$。

</div>

<div data-mb-solution="ch79-ex02-answer" data-mb-for="ch79-ex02">

**79.2 解。** 左作用为左乘时，79.1 的公式化为乘法 $W(a\otimes b)=ab$，内积等式为 $\langle ab,a'b'\rangle=b^*a^*a'b'=\langle a\otimes b,a'\otimes b'\rangle$。故酉同构结论成立。平衡关系明确给出 $a\otimes b=(1\cdot a)\otimes b=1\otimes ab$，而不是等到某个表示的像中才偶然相等。于是每个有限和都能写成 $1\otimes c$ 的形式。

</div>

<div data-mb-solution="ch79-ex03-answer" data-mb-for="ch79-ex03">

**79.3 解。** 对列 $b=(b_i)\in B^n$，令
$$
W(b\otimes y)=(\sigma(b_i)y)_{i=1}^n.
$$
这尊重平衡关系。两纯张量像的内积为
$$
\sum_i\langle y,\sigma(b_i^*b'_i)y'\rangle
=\langle y,\sigma(\langle b,b'\rangle_B)y'\rangle.
$$
因此它延拓为内积保持映射。标准列 $e_i$ 的张量像恰在第 $i$ 位放任意 $y$，故有限和可表示整个 $F^n$，映射满射。若 $a=(a_{ij})$ 左乘 $B^n$，则
$$
W((ab)\otimes y)_i=\sum_j\sigma(a_{ij})\sigma(b_j)y,
$$
所以在此酉同构下 $a\otimes1$ 就是矩阵 $[\sigma(a_{ij})]$ 作用于 $F^n$。

</div>

<div data-mb-solution="ch79-ex04-answer" data-mb-for="ch79-ex04">

**79.4 解。** 由内积定义，
$$
\langle\xi\otimes\eta,\xi\otimes\eta\rangle_C
=\langle\eta,\sigma(\langle\xi,\xi\rangle_B)\eta\rangle_C
=\Psi(\Phi(1_{\mathcal A})).
$$
两映射均含幺时该值为 $1_C$，故范数平方为一，范数为一。一般情形中该值仍正，但范数不必为一；若 $\Phi=0$ 则 $\xi$ 本身为零（因自内积零），张量向量也为零，内积为零。

</div>

<div data-mb-solution="ch79-ex05-answer" data-mb-for="ch79-ex05">

**79.5 解。** 对 $\Phi(\lambda)=\lambda1_B$，取 $E_\Phi=B$，内积 $x^*y$、左作用标量乘法、循环向量 $1_B$。因为循环向量的右 $B$ 倍数就是整个 $B$，它最小。对 $\Psi(b)=\frac12\operatorname{Tr}(b)$，取 $E_\Psi=M_2(\mathbb C)$，内积 $\frac12\operatorname{Tr}(x^*y)$、左作用矩阵乘法、循环向量 $1_B$；此内积正定且有限维完备，左矩阵作用伴随为共轭转置，且左倍数生成整个矩阵空间，故最小。两模内张量 $B\otimes_B E_\Psi$ 由练习 79.1 等同于 $E_\Psi$，复维数为四，循环张量向量 $1_B\otimes1_B$ 对应矩阵单位 $1_B$。复合为 $\Psi(\Phi(\lambda))=\lambda$，其最小循环模为 $\mathbb C$，维数一。张量后左代数和右代数都为标量，所以循环张成在四维模中只包含单位矩阵的一维线性空间，严格小于整个张量模。

</div>

## 第八十章

<div data-mb-solution="ch80-ex01-answer" data-mb-for="ch80-ex01">

**80.1 解。** $E^{\otimes n}\cong\mathcal A$ 由连续乘法逐次利用练习 79.2 得出；例如 $x_1\otimes\cdots\otimes x_n$ 对应 $x_1\cdots x_n$，保持正确乘法次序及内积。从次数零开始取这些标准模的可数直和，即得 $H_{\mathcal A}$（仅将指标重新起为零）。于是 $T_x(a_0,a_1,\ldots)=(0,xa_0,xa_1,\ldots)$，伴随为 $(b_0,b_1,\ldots)\mapsto(x^*b_1,x^*b_2,\ldots)$。对 $x=1$ 是右移。

</div>

<div data-mb-solution="ch80-ex02-answer" data-mb-for="ch80-ex02">

**80.2 解。** 由于 $\langle e_i,e_j\rangle=\delta_{ij}1$，命题 80.3 给
$$
T_{e_i}^*T_{e_j}=\delta_{ij}1_{\mathcal F(E)}.
$$
每个伴随都杀掉真空层，故 $T_{e_i}^*\Omega=0$。对长度 $n$ 的字 $\mu=(i_1,\ldots,i_n)$，记 $S_\mu=T_{e_{i_1}}\cdots T_{e_{i_n}}$。则 $S_\mu^*S_\nu=T_{e_{i_n}}^*\cdots T_{e_{i_1}}^*T_{e_{j_1}}\cdots T_{e_{j_n}}$，依次由内侧比较 $i_1,j_1$，若不同则为零，相同则消去首对继续比较。最终为 $\delta_{\mu\nu}1$。因此这些字产生算子均等距且等长异字的值域正交。空字对应单位。

</div>

<div data-mb-solution="ch80-ex03-answer" data-mb-for="ch80-ex03">

**80.3 解。** 定义中 $\pi_\infty(a)$ 在第 $n$ 层的作用是 $\varphi_n(a)$，没有次数之间的混合。它在 $\Omega$ 上给 $(a,0,\ldots)$，所以 $\langle\Omega,\pi_\infty(a)\Omega\rangle=1^*a=a$。$T_x\Omega$ 只在一次层有分量 $x$，因直和内积中不同次数正交，$\langle\Omega,T_x\Omega\rangle=0$。若 $\pi_\infty(a)=0$，第一项内积就强制 $a=0$。因此真空层已经保证 Fock 表示忠实，与 $E$ 上的原左作用是否忠实无关。

</div>

<div data-mb-solution="ch80-ex04-answer" data-mb-for="ch80-ex04">

**80.4 解。** 自内积 $(|x|^2,0)$ 正且正定，范数为 $|x|$；右模性和伴随对称直接成立，所以 $E$ 完备。左乘第二坐标是含幺星同态到可伴随算子，因为标量乘法的伴随为共轭乘法。取 $p=(1,0)$，则 $xp=x$ 对每个 $x$ 成立，但 $\varphi(p)y=0$ 对每个 $y$ 成立。因此平衡关系给 $x\otimes y=xp\otimes y=x\otimes\varphi(p)y=0$。全部代数张量为零，故二次层和其后全部高次层均为零，Fock 模只有 $\mathcal A\oplus E$ 两层。

</div>

<div data-mb-solution="ch80-ex05-answer" data-mb-for="ch80-ex05">

**80.5 解。** 由产生关系，
$$
T_x^*T_yT_z\Omega=\pi_\infty(\langle x,y\rangle)T_z\Omega.
$$
在一次层的值为 $\varphi(\langle x,y\rangle)z$，其余层零。再利用 $(T_xT_y)^*=T_y^*T_x^*$ 及第一项结果，
$$
T_y^*T_x^*T_zT_w\Omega
=T_y^*\bigl(\varphi(\langle x,z\rangle)w\bigr).
$$
于是答案在真空层为 $\langle y,\varphi(\langle x,z\rangle)w\rangle\in\mathcal A$。这正是两个二次张量的内积；不能将 $\langle x,z\rangle$ 当成可与其余因子随意交换的复数。

</div>

## 第八十一章

<div data-mb-solution="ch81-ex01-answer" data-mb-for="ch81-ex01">

**81.1 解。** 在标准模中 $\theta_{1,1}x=1\langle1,x\rangle=x$，故 $\{1\}$ 为有限框架。由练习 80.1，$S=T_1$ 为右移，命题 81.1 给 $1-SS^*=P_0$，而命题 80.3 给 $S^*S=1$。商中 $P_0$ 变为零，所以 $\overline S\overline S^*=\overline S^*\overline S=1$。该例每个次数层都是非零的 $\mathcal A$，故由 81.2 节的判据商不是零代数，$\overline S$ 确为非零商的酉元。

</div>

<div data-mb-solution="ch81-ex02-answer" data-mb-for="ch81-ex02">

**81.2 解。** $\sum_i\theta_{e_i,e_i}=1_E$，所以命题 81.1 给 $1-\sum_i T_{e_i}T_{e_i}^*=P_0$。另一方面命题 80.3 给 $T_{e_i}^*T_{e_j}=\delta_{ij}1$。取商后真空投影消失，便得到两条所求关系。因为 $r\ge1$，练习 80.2 中字 $S_{1\cdots1}=T_{e_1}^n$ 是等距，其作用于单位真空向量所得的第 $n$ 层向量范数为一，故每个次数层非零。由 81.2 节商非零结论，它的单位非零。

</div>

<div data-mb-solution="ch81-ex03-answer" data-mb-for="ch81-ex03">

**81.3 解。** 在标准无限列中，$S^n\Omega=e_n$，其中 $e_n$ 是第 $n$ 次坐标的单位列。故
$$
S^nP_0(S^m)^*=S^n\theta_{\Omega,\Omega}(S^m)^*=\theta_{e_n,e_m}.
$$
这只把输入的第 $m$ 次坐标值放到第 $n$ 次，其余坐标为零。记这个算子为 $F_{nm}$，则 $F_{nm}F_{k\ell}=\delta_{mk}F_{n\ell}$，$F_{nm}^*=F_{mn}$，均由秩一乘积公式或直接逐坐标计算得到。

</div>

<div data-mb-solution="ch81-ex04-answer" data-mb-for="ch81-ex04">

**81.4 解。** 由生成元的规范权重，$\pi_\infty(a)T_xT_y^*$ 的次数权重为 $0+1-1=0$，$T_x^*\pi_\infty(b)$ 的权重为 $-1$，$T_xT_y$ 的权重为 $2$。归一化圆周测度下 $\int z^k\,dz=0$ 对非零整数 $k$ 成立，而 $k=0$ 时为一。所以
$$
\mathbb E_\gamma(\pi_\infty(a)T_xT_y^*)=\pi_\infty(a)T_xT_y^*,\qquad
\mathbb E_\gamma(T_x^*\pi_\infty(b))=0,\qquad
\mathbb E_\gamma(T_xT_y)=0.
$$
这三式是按总次数权重判断，而不是按单项式的字面长度判断。

</div>

<div data-mb-solution="ch81-ex05-answer" data-mb-for="ch81-ex05">

**81.5 解。** 在该模 $E=\mathbb C$ 中取 $\eta=1$，有 $\langle\eta,x\rangle=(x,0)$，因此 $\theta_{\eta,\eta}x=\eta(x,0)=x$，故为单向量框架。由练习 80.4，$\mathcal F(E)=\mathcal A\oplus E$。其中 $\Omega=(1,0)$ 和 $\widehat\eta=(0,\eta)$ 的两份秩一算子分别是两直和分量的投影，故它们的和为模恒等算子。这给出 Fock 模有限框架并说明 $1\in\mathcal K(\mathcal F(E))$。由定理 81.2，模紧代数是 Fock Toeplitz 代数的双边理想；含单位的双边理想必为全代数，故具体商为零。这并不反驳练习 81.2，因为本例只有有限多个非零次数层。

</div>

## 第八十二章

<div data-mb-solution="ch82-ex01-answer" data-mb-for="ch82-ex01">

**82.1 解。** 令 $p=(1,0)\ne0$，$S$ 在标准模 $X=\mathcal A$ 上为左乘 $p$，所以也是非零正交投影。由练习 79.1，$X\otimes_\mathcal A E\cong E$，识别映射为 $a\otimes y\mapsto\varphi(a)y$。在此识别下，$(S\otimes1)(a\otimes y)=(pa)\otimes y$ 对应 $\varphi(pa)y=\varphi(p)\varphi(a)y=0$，因为原左作用只读取第二分量。因此它是零算子，证实忠实性假设的作用。

</div>

<div data-mb-solution="ch82-ex02-answer" data-mb-for="ch82-ex02">

**82.2 解。** 单层标准列内积为 $\langle e_i,e_j\rangle=\delta_{ij}1$，且 $\sum_i\theta_{e_i,e_i}=1_E$。对长度 $n$ 的标准张量字，内积按从第一因子到最后的递归计算。第一因子相异时中间代数元素为零，内积为零；相同时该元素为单位，递归到后一层的标准字。因此两字的内积恰为 Kronecker δ 乘单位。命题 82.2 保证这些字构成有限框架，所以它们的右倍数线性张成整个张量模。令 $e_\mu$ 表示标准字，映射 $(a_\mu)\mapsto\sum_\mu e_\mu a_\mu$ 保持内积且满射，因此 $E^{\otimes n}\cong\mathcal A^{r^n}$。由命题 68.4，$K_n\cong M_{r^n}(\mathcal A)$。$n=0$ 约定只有空字，对应 $K_0\cong\mathcal A$。

</div>

<div data-mb-solution="ch82-ex03-answer" data-mb-for="ch82-ex03">

**82.3 解。** 每个次数层都与 $\mathcal A$ 同构，且 $a\in K_n\cong\mathcal A$ 代表左乘 $a$。$j_n(a)$ 把次数低于 $n$ 的坐标置零，对所有次数 $\ell\ge n$ 的坐标 $\xi_\ell$ 左乘 $a$。而在相同识别下 $\alpha_n(a)=a$。故 $j_n(a)-j_{n+1}(a)$ 仅在第 $n$ 次坐标有左乘 $a$ 的作用，即 $\theta_{e_n a,e_n}$，这是模秩一算子，当然模紧。

</div>

<div data-mb-solution="ch82-ex04-answer" data-mb-for="ch82-ex04">

**82.4 解。** 由上一题，每个 $K_n\cong\mathcal A$，而 $\alpha_n$ 在此识别下恒等。故递增极限还是 $\mathcal A$，其在商中由基础代数的忠实像识别。记 $S=T_1$，对任意次数 $n$ 和 $x,y\in E^{\otimes n}\cong\mathcal A$，有 $T^{(n)}_x=S^n\pi_\infty(x)$。$S$ 与逐坐标左乘交换，在商中 $S$ 化为酉，故
$$
\overline T^{(n)}_x(\overline T^{(n)}_y)^*
=\overline S^n \overline\pi(xy^*)\overline S^{*n}
=\overline\pi(xy^*).
$$
因此全部同次词已经落入基础代数的像，符合核代数的识别。

</div>

<div data-mb-solution="ch82-ex05-answer" data-mb-for="ch82-ex05">

**82.5 解。** 在内侧先利用 $T_y^*T_z=\pi_\infty(\langle y,z\rangle)$，得到
$$
T_xT_y^*T_zT_w^*
=T_x\pi_\infty(\langle y,z\rangle)T_w^*
=T_{x\langle y,z\rangle}T_w^*.
$$
最后一步为右模作用关系 $T_x\pi_\infty(a)=T_{xa}$。该结果的产生向量中是 $x$ 右乘代数内积，而不能将这一内积无条件移到 $x$ 左侧。

</div>

## 第八十三章

<div data-mb-solution="ch83-ex01-answer" data-mb-for="ch83-ex01">

**83.1 解。** Toeplitz 关系以及 $C^*$ 恒等式给
$$
\|t(x)\|^2=\|t(x)^*t(x)\|
=\|\pi(\langle x,x\rangle)\|\le\|\langle x,x\rangle\|=\|x\|^2.
$$
故 $\|t(x)\|\le\|x\|$，若 $\pi$ 忠实还得到等号。对于指定字，范数次乘性和星同态收缩性给出
$$
\|\pi(a_1)t(x)t(y)^*\pi(a_2)\|
\le\|a_1\|\|x\|\|y\|\|a_2\|.
$$
右侧只依赖于所给生成元，故对所有表示一致成立；这正是普遍范数可取有限上确界的原因。

</div>

<div data-mb-solution="ch83-ex02-answer" data-mb-for="ch83-ex02">

**83.2 解。** $t_2(\eta_i\otimes\eta_j)=t(\eta_i)t(\eta_j)$，所以有限求和
$$
\begin{aligned}
\sum_{i,j}t_2(\eta_i\otimes\eta_j)t_2(\eta_i\otimes\eta_j)^*
&=\sum_i t(\eta_i)\left(\sum_jt(\eta_j)t(\eta_j)^*\right)t(\eta_i)^*\\
&=\sum_i t(\eta_i)t(\eta_i)^*=1_D .
\end{aligned}
$$
两次单位替换分别使用单层有限框架的协变关系。这里不要求 $t(\eta_i)$ 具有正交值域，框架不一定正交。

</div>

<div data-mb-solution="ch83-ex03-answer" data-mb-for="ch83-ex03">

**83.3 解。** 由高次 Toeplitz 关系及右模性，
$$
t_n(x)t_n(y)^*t_n(z)t_n(w)^*
=t_n(x)\pi(\langle y,z\rangle)t_n(w)^*
=t_n(x\langle y,z\rangle)t_n(w)^*.
$$
模紧秩一算子满足 $\theta_{x,y}\theta_{z,w}=\theta_{x\langle y,z\rangle,w}$。在 $J_n$ 的秩一实现下正好得到上式，所以两个乘法规则相容。

</div>

<div data-mb-solution="ch83-ex04-answer" data-mb-for="ch83-ex04">

**83.4 解。** 取标准正交基 $(e_i)_{i=1}^r$，基础表示只能是 $\pi(\lambda)=\lambda1_D$。令 $s_i=t(e_i)$，则 Toeplitz 内积关系恰为 $s_i^*s_j=\delta_{ij}1_D$；这说明每个 $s_i$ 等距且异 $i$ 的值域正交。而协变关系为 $\sum_i s_i s_i^*=1_D$。反之给定这些等距元，令 $t(x)=\sum_i x_i s_i$，直接验证内积、标量左右作用、协变式，便得到上述对应表示。若代数由这些 $s_i$ 生成，存在范数连续规范作用 $s_i\mapsto zs_i$，且 $D$ 非零使标量表示忠实，那么定理 83.3 保证从普遍协变代数的映射为同构。特别地本章的有限模推广在此恢复第23章的 Cuntz 型关系和规范唯一性。

</div>

<div data-mb-solution="ch83-ex05-answer" data-mb-for="ch83-ex05">

**83.5 解。** $\mathcal A=E=\mathbb C$，在 $D=\mathbb C$ 中取 $\pi(\lambda)=\lambda$，$t(x)=x$。有 $t(x)^*t(y)=\bar x y=\pi(\langle x,y\rangle)$，左右标量作用相容，且 $t(1)t(1)^*=1$，所以是协变表示。$\pi$ 显然忠实。普遍代数中的 $s=t_u(1)$ 为酉元，且 $s\ne1$：若 $s=1$，规范作用固定 $1$，却应将 $s$ 送为 $zs=z1$ 对任意 $z\in\mathbb T$ 成立，取 $z=-1$ 矛盾。因此 $s-1$ 是一个非零元素，而该协变表示的普遍映射将其送到 $1-1=0$，故不忠实。缺少的是对应生成代数上的规范作用；在标量代数中不存在把单位送到非平凡圆周倍数的含幺星自同构。

</div>

## 第八十四章

<div data-mb-solution="ch84-ex01-answer" data-mb-for="ch84-ex01">

**84.1 解。** $d=1$ 意味每个点有且仅有一个原像，$\sigma$ 连续双射；紧空间到 Hausdorff 空间的连续双射为同胚。因此
$$
\langle\xi,\eta\rangle(y)
=\overline{\xi(\sigma^{-1}(y))}\eta(\sigma^{-1}(y)).
$$
对框架向量常函数 $1$，$(1\langle1,\xi\rangle)(x)=\langle1,\xi\rangle(\sigma(x))=\xi(x)$，故 $\theta_{1,1}=1_E$。定义 $W:E\to\mathcal A$，$W\xi=\xi\circ\sigma^{-1}$，则 $W(\xi a)=(W\xi)a$，由内积表达式见它保持内积，并且逆为 $b\mapsto b\circ\sigma$。所以这是标准右模的酉同构。在此识别下左作用由函数 $a\circ\sigma^{-1}$ 的左乘给出。

</div>

<div data-mb-solution="ch84-ex02-answer" data-mb-for="ch84-ex02">

**84.2 解。** 若 $x^2=y$，两原像为 $x,-x$。由于 $|x|=1$，
$$
\langle\xi,\xi\rangle(y)=|1+x|^2+|1-x|^2=4.
$$
所以 $\|\xi\|_E=2$。一致范数 $\sup_{|z|=1}|1+z|=2$（在 $z=1$ 达到），恰也为二。虽在此函数上两范数相等，但这不是一般恒等式，例如常函数 $1$ 的模范数为 $\sqrt2$、一致范数为一。

</div>

<div data-mb-solution="ch84-ex03-answer" data-mb-for="ch84-ex03">

**84.3 解。** 因纤维包含 $d$ 个点，$\langle1,1\rangle=d\cdot1$，故 $\|\xi\|_E=\sqrt d$。张量内积为
$$
\langle1\otimes1,1\otimes1\rangle
=\langle1,\varphi(d\cdot1)1\rangle=d^2\cdot1,
$$
所以 $\|\xi\otimes\eta\|=d$。也可用定理 84.3：$W(1\otimes1)=1$，而 $\sigma^2$ 的每个纤维有 $d^2$ 个点，给出同样答案。对这里的常函数，纯张量范数界恰达到等号。

</div>

<div data-mb-solution="ch84-ex04-answer" data-mb-for="ch84-ex04">

**84.4 解。** 固定 $y$。对某个 $\alpha$，若 $\chi_\alpha(y)=0$，这组框架向量在全部纤维点上为零；否则每个片 $W_{\alpha,j}$ 有恰好一个纤维点，其上 $|\eta_{\alpha,j}|^2=\chi_\alpha(y)$，所以 $\langle\eta_{\alpha,j},\eta_{\alpha,j}\rangle(y)=\chi_\alpha(y)$。对 $j=1,\ldots,d$ 求和得 $d\chi_\alpha(y)$，再对 $\alpha$ 求和为 $d$。这个证明只使用覆盖片性质以及 $\sum_\alpha\chi_\alpha=1$，完全不要求框架正交；不同 $\alpha$ 的框架向量可能在同一纤维有重叠。

</div>

<div data-mb-solution="ch84-ex05-answer" data-mb-for="ch84-ex05">

**84.5 解。** 对 $k<d-1$，逐点左乘坐标给 $\varphi(z)\eta_k=\eta_{k+1}$。而对于最后一项，$\varphi(z)\eta_{d-1}=d^{-1/2}z^d=\eta_0\cdot z$，这里右模乘 $z$ 恰在 $\sigma(x)=x^d$ 处取值。故左作用矩阵在第 $k$ 列（$0\le k<d-1$）的第 $k+1$ 行放 $1$，最后一列的首行放坐标函数 $z$，其余为零，即带末端相位的循环置换矩阵。每列恰有一个酉系数，不同列在不同行，故矩阵的共轭转置乘它和它乘共轭转置都为单位。$d=1$ 时矩阵就是单个酉函数 $z$。

</div>

## 第八十五章

<div data-mb-solution="ch85-ex01-answer" data-mb-for="ch85-ex01">

**85.1 解。** 沿三次单位根相位的纤维平均，$-4$ 不被三整除，故 $L(z^{-4})=0$。$6=3\cdot2$，所以 $L(z^6)(y)=y^2$，即 $L(z^6)=z^2$。再拉回 $\alpha$ 得 $\alpha L(z^6)(x)=(x^3)^2=x^6$。此外 $L(z)=L(z^{-1})=0$，但 $L(zz^{-1})=L(1)=1$，所以 $L$ 不是乘法映射。

</div>

<div data-mb-solution="ch85-ex02-answer" data-mb-for="ch85-ex02">

**85.2 解。** $V_i=U^iS$ 都等距且值域投影为 $P_i=V_iV_i^*$。由假设 $\sum_iP_i=1$，各 $P_i$ 为正交投影。对固定 $i$，$\sum_{j\ne i}P_iP_jP_i=0$，每项正，故每项为零，继而 $P_jP_i=0$。因此若 $i\ne j$，$V_i^*V_j=V_i^*P_iP_jV_j=0$。而 $i=j$ 时 $V_i^*V_i=S^*S=1$。这同时说明第三条关系可以看成正交等距族的值域投影和为单位。

</div>

<div data-mb-solution="ch85-ex03-answer" data-mb-for="ch85-ex03">

**85.3 解。** $-5=2(-3)+1$，所以由命题 85.3 中的整数除法计算 $S^*U^{-5}S=0$。$-4=2(-2)+0$，故 $S^*U^{-4}S=U^{-2}$。第一条关系对负整数成立，$SU^{-3}=U^{-6}S$。纤维平均 $L$ 在奇数指数上给零，在偶数指数上将指数除以二；$\alpha$ 则将指数乘以二。这三个答案分别与 $S^*\pi(a)S=\pi(L(a))$ 及 $S\pi(a)=\pi(\alpha(a))S$ 一致。

</div>

<div data-mb-solution="ch85-ex04-answer" data-mb-for="ch85-ex04">

**85.4 解。** 二次覆盖的标准框架为 $\eta_0(z)=1/\sqrt2$、$\eta_1(z)=z/\sqrt2$。因为 $t(\xi)=\sqrt2\,\pi(\xi)S$，其产生元分别为 $S$ 与 $US$。于是
$$
(US)(US)=U(SU)S=U^3S^2,\qquad
S(US)=(SU)S=U^2S^2.
$$
因 $z\mapsto z^4$ 对应的四元框架为 $z^k/2$（$0\le k<4$），这两个结果也可理解为二次覆盖框架中指数为三和二的产生字。

</div>

<div data-mb-solution="ch85-ex05-answer" data-mb-for="ch85-ex05">

**85.5 解。** $d=1$ 时每个 $y$ 的唯一原像为 $\sigma^{-1}(y)$，故 $L(a)(y)=a(\sigma^{-1}(y))$。$\alpha(a)=a\circ\sigma$ 现在是自同构，且 $L=\alpha^{-1}$。由练习 84.1，框架为常函数 $1$，所以协变关系给 $SS^*=1$，此外 $S^*S=1$，它为酉。由 $S\pi(a)=\pi(\alpha(a))S$ 得
$$
S\pi(a)S^*=\pi(\alpha(a)).
$$
于是整数 $n\mapsto S^n$ 是酉表示，协变作用为 $n\mapsto\alpha^n$；转移关系 $S^*\pi(a)S=\pi(\alpha^{-1}(a))$ 由该等式自动推出。不再有额外约束，所有自同构的协变酉表示都能满足覆盖关系，故普遍生成代数正是对应整数群作用的全交叉积。

</div>

## 第八十六章

<div data-mb-solution="ch86-ex01-answer" data-mb-for="ch86-ex01">

**86.1 解。** 第1层已按标准右模识别，所以命题 86.1 的公式给
$$
W(\xi\otimes\eta)=\beta^{-1}(\xi)\eta.
$$
左作用在第一因子，$\varphi(a)\xi=\beta^{-1}(a)\xi$。于是
$$
W(\varphi(a)\xi\otimes\eta)
=\beta^{-1}(\beta^{-1}(a)\xi)\eta
=\beta^{-2}(a)W(\xi\otimes\eta).
$$
因此左作用变为左乘 $\beta^{-2}(a)$，如所求。乘法次序始终是扭转后的第一因子在左，第二因子在右。

</div>

<div data-mb-solution="ch86-ex02-answer" data-mb-for="ch86-ex02">

**86.2 解。** 对 $x=(x_n)_{n\ge0}$，$S^*D_\beta(a)x$ 的第 $n$ 个坐标是 $\beta^{-(n+1)}(a)x_{n+1}$，这也正是 $D_\beta(\beta^{-1}(a))S^*x$ 的第 $n$ 坐标。因此 $S^*D_\beta(a)S=D_\beta(\beta^{-1}(a))$，用了 $S^*S=1$。另一方面，
$$
SD_\beta(a)S^*=D_\beta(\beta(a))SS^*
=D_\beta(\beta(a))(1-P_0).
$$
第二式无法在原单边空间上消掉 $P_0$；只有商中该投影为零才得到完整的自同构实现。

</div>

<div data-mb-solution="ch86-ex03-answer" data-mb-for="ch86-ex03">

**86.3 解。** $(S^*)^m$ 把原第 $m$ 次坐标 $x_m$ 移到真空位；$P_0$ 保留它而删除其他坐标。$D_\beta(a)$ 在真空位作用为左乘 $a$，随后 $S^n$ 把 $ax_m$ 放到第 $n$ 位。因此该算子只从第 $m$ 个输入坐标向第 $n$ 个输出坐标左乘 $a$，其余位置全为零。它恰是 $\theta_{e_n a,e_m}$，其中标准列以次数零为起点。特别地全部单项矩阵算子都由真空投影生成。

</div>

<div data-mb-solution="ch86-ex04-answer" data-mb-for="ch86-ex04">

**86.4 解。** 取 $X=U,Y=U^{-1}$ 时，$PXY P$ 在单边列模上为单位，而 $PX PYP$ 限制为 $SS^*=1-P_0$，故缺陷恰为 $P_0$。交换二者后，$PXY P$ 仍为单位，但两份压缩相乘为 $S^*S=1$，缺陷为零。这说明压缩缺陷取决于因子的顺序。第一种次序中从真空位向负次数移动再返回的部分被中间投影遗漏，第二种次序没有此问题。

</div>

<div data-mb-solution="ch86-ex05-answer" data-mb-for="ch86-ex05">

**86.5 解。** $\beta=\operatorname{id}$ 时，$D_\beta(a)$ 是在每个坐标上都左乘 $a$ 的常对角算子；$S$ 仍是右移且与 $D_\beta(a)$ 交换。商中 $\bar S$ 为酉，与基础表示 $\bar D_\beta(\mathcal A)$ 交换。由连续函数演算，任意这样一个酉元给出 $C(\mathbb T)$ 的含幺表示，把坐标函数送为该酉元；此表示的像与基础代数的像交换。于是平凡自同构的全交叉积所普遍规定的协变表示，恰等价于 $\mathcal A$ 与 $C(\mathbb T)$ 的两份含幺交换表示。后者正是最大张量积的普遍性质，故两代数的普遍同态在生成元上互逆，得到 $\mathcal A\otimes_{\max}C(\mathbb T)$。

</div>

## 第八十七章

<div data-mb-solution="ch87-ex01-answer" data-mb-for="ch87-ex01">

**87.1 解。** 从左端开始，通过第一个 $S_2$ 得
$$
\begin{aligned}
\pi(a)S_2S_1S_2
&=S_2\pi(\alpha_2(a))S_1S_2\\
&=S_2S_1\pi(\alpha_1(\alpha_2(a)))S_2\\
&=S_2S_1S_2\pi((\alpha_2\circ\alpha_1\circ\alpha_2)(a)).
\end{aligned}
$$
对示例的坐标函数 $u$，依次为 $\alpha_2(u)=u^2$，$\alpha_1(u^2)=e^{2i\theta}u^2$，$\alpha_2(e^{2i\theta}u^2)=e^{2i\theta}u^4$。故最后系数为 $\pi(e^{2i\theta}u^4)$。这来自字母次序实际规定的复合，而不是可以交换的指数计数。

</div>

<div data-mb-solution="ch87-ex02-answer" data-mb-for="ch87-ex02">

**87.2 解。** 由定理 87.3，末字母分组后，两个块分别为
$$
\begin{pmatrix}0&\alpha_1(b)\\0&0\end{pmatrix},
\qquad
\begin{pmatrix}0&\alpha_2(b)\\0&0\end{pmatrix}.
$$
第一层矩阵 $B$ 在普遍代数中实现为 $S_1\pi(b)S_2^*$。插入 $\sum_jS_jS_j^*=1$ 并移动 $\pi(b)$，
$$
S_1\pi(b)S_2^*
=\sum_{j=1}^2 S_{1j}\pi(\alpha_j(b))S_{2j}^*.
$$
这正是在末字母为 $j$ 的块内，仅有第一行第二列的矩阵元素 $\alpha_j(b)$，与上述矩阵完全一致。

</div>

<div data-mb-solution="ch87-ex03-answer" data-mb-for="ch87-ex03">

**87.3 解。** 第 $n$ 层有 $r^n$ 份标准列，因此
$$
K_n\cong M_{r^n}(M_d(\mathbb C))\cong M_{dr^n}(\mathbb C).
$$
各端同态恒等，所以末字母重新排序后，嵌入 $K_n\to K_{n+1}$ 为 $B\mapsto\operatorname{diag}(B,\ldots,B)$，重复 $r$ 次。它保持单位、乘法和范数。由定理 87.3，核代数为这些有限维矩阵代数经嵌入后的并的范数闭包，因此是 AF 代数。若 $r=1$，每层都是 $M_d(\mathbb C)$，嵌入恒等，极限就是该矩阵代数本身。

</div>

<div data-mb-solution="ch87-ex04-answer" data-mb-for="ch87-ex04">

**87.4 解。** 利用 $S_i^*S_j=\delta_{ij}1$，从靠近乘积中央的首字母对开始依次消去。如果 $\nu=\mu\lambda$，则 $S_\mu^*S_\nu=S_\mu^*S_\mu S_\lambda=S_\lambda$；如果 $\mu=\nu\lambda$，则 $S_\mu^*S_\nu=S_\lambda^*S_\nu^*S_\nu=S_\lambda^*$。两字相等时 $\lambda$ 为空字，两条公式都给单位。若二者均非对方前缀，则在某一共同位置出现不同字母且之前的字母都相等，逐对消去后在此位置得到零。因此 $S_\mu^*S_\nu=0$。这里没有插入任何基础代数系数，故没有额外扭转。

</div>

<div data-mb-solution="ch87-ex05-answer" data-mb-for="ch87-ex05">

**87.5 解。** 规范作用固定 $\pi(a)$，而每个 $S_i$ 乘同一个 $z\in\mathbb T$，其伴随乘 $\bar z$。因此
$$
\gamma_z(S_\mu\pi(a)S_\nu^*)=z^{|\mu|-|\nu|}S_\mu\pi(a)S_\nu^*.
$$
当 $|\mu|=3,|\nu|=2$，指数为一，圆周平均为零；若两字等长，指数为零，平均等于原元素。端同态只决定移动 $\pi(a)$ 穿过字时的系数变换，而 $\pi(a)$ 本身的规范权重为零，所以复合端同态的次序不会改变总次数差。

</div>

## 第八十八章

<div data-mb-solution="ch88-ex01-answer" data-mb-for="ch88-ex01">

**88.1 解。** 单边右移满足 $S^*S=1_H$、$SS^*=1_H-P_1$，其中 $P_1=\theta_{e_1,e_1}$ 为首坐标投影。故在模紧商里 $q(S)^*q(S)=q(S)q(S)^*=1$，$q(S)^*=q(S^*)$ 是其逆。同理 $q(S)$ 是 $q(S^*)$ 的逆。两份算子因此都模 Fredholm；选择对方为参数逆时，一侧乘积没有缺陷，另一侧缺陷为 $-P_1$，模紧。

</div>

<div data-mb-solution="ch88-ex02-answer" data-mb-for="ch88-ex02">

**88.2 解。** $T-1_H$ 仅在首坐标出现左乘 $a-1$ 的算子，是秩一算子 $\theta_{e_1(a-1),e_1}$，所以 $q(T)=1$，$T$ 模 Fredholm。若 $Tx=0$，则首坐标函数满足 $t x_1(t)=0$，对 $t>0$ 得 $x_1(t)=0$，连续性给 $x_1(0)=0$；其余坐标本来就是 $x_j=0$，故核为零。

但是首坐标值域为 $a\mathcal A$。令 $f(t)=\sqrt t$，它不是 $a\mathcal A$ 的元素，因为若 $f=ag$ 则 $g(t)=1/\sqrt t$ 对 $t>0$，不能连续延拓至零。另一方面 $g_\varepsilon(t)=\sqrt t/(t+\varepsilon)$ 是连续函数，$a g_\varepsilon\to f$ 一致（例如误差 $\varepsilon\sqrt t/(t+\varepsilon)\le\sqrt{\varepsilon}/2$）。于是标准列 $(a g_\varepsilon,0,\ldots)$ 属于值域，并收敛至不在值域的 $(f,0,\ldots)$，所以值域不闭。

</div>

<div data-mb-solution="ch88-ex03-answer" data-mb-for="ch88-ex03">

**88.3 解。** $R=(T,i_1)$，故 $RR^*=TT^*+P_1$。由于 $T$ 自伴，其首坐标对角系数为 $t$、其他为单位，$RR^*$ 的首坐标对角系数为 $t^2+1$，其他为单位，因此 $RR^*\ge1_H$，存在有界对角逆。直接看 $R(x,b)=0$，对 $j\ge2$ 必有 $x_j=0$，且 $b=-a x_1$。故
$$
\ker R=\{((g,0,\ldots),-ag):g\in\mathcal A\}.
$$
这个模与 $\mathcal A$ 代数同构；更具体地取 $g=(1+a^*a)^{-1/2}h$，则核向量的自内积为 $h^*h$，得到酉模同构。

</div>

<div data-mb-solution="ch88-ex04-answer" data-mb-for="ch88-ex04">

**88.4 解。** $RQ=1_Y$，且 $(QR)^*=R^*(RR^*)^{-1}R=QR$，$(QR)^2=Q(RQ)R=QR$。所以 $QR$ 与 $1_X-QR$ 是互补自伴投影。$QR$ 的像为 $QY$：一方向由公式，另一方向由 $QRQy=Qy$。$1_X-QR$ 的像为 $\ker R$，因为 $R(1_X-QR)=0$，且在核上该算子是恒等。因此 $X=QY\oplus\ker R$ 为正交直和。$Q$ 为有界右逆但不必等距；这里的正交性来自投影而非对 $Q$ 范数的额外假设。

</div>

<div data-mb-solution="ch88-ex05-answer" data-mb-for="ch88-ex05">

**88.5 解。** 若模紧算子 $K$ 在 $\mathcal L(H_\mathcal A)$ 中可逆，则 $1_H=K^{-1}K$ 属于模紧双边理想，与第七十章恒等非紧的结论矛盾。若增广核投影恰等于源模的恒等投影，而它又模紧，则源模恒等是模紧的。将其压缩到标准无限列直和分量，秩一算子的压缩仍是该分量上的秩一算子，取范数极限即得此分量的恒等模紧，仍矛盾。事实上满射到非零标准模的核也不可能是整个源模。

</div>

## 第八十九章

<div data-mb-solution="ch89-ex01-answer" data-mb-for="ch89-ex01">

**89.1 解。** 若 $T$ 可逆，则可选空增广 $R=T$，核为零，故指数为零。对任意模紧 $K$，$q(1_H+K)=1$，因此是 Fredholm。定理 89.2 由模紧扰动不变性给 $\operatorname{ind}_{\mathcal A}(1_H+K)=\operatorname{ind}_{\mathcal A}(1_H)=0$。即使 $1_H+K$ 不可逆，指数仍然为零；例如 $K=-P_1$ 时有非零有限坐标核，却仍满足这个结论。

</div>

<div data-mb-solution="ch89-ex02-answer" data-mb-for="ch89-ex02">

**89.2 解。** 选 $R=(T,i_1)$。练习 88.3 已证它满射且 $\ker R\cong\mathcal A$，因此
$$
\operatorname{ind}_{\mathcal A}(T)
=[\mathcal A]-[\mathcal A]=0.
$$
虽然原来的 $T$ 核为零，却不满射，其值域甚至不闭，不能直接取空增广来使用指数定义。原核的类也不能单独确定一般 Fredholm 指数；例如单边右移同样具有零核，却有负的单位投影类作为指数。此题通过增广核减去自由增广类才得到合法结论。

</div>

<div data-mb-solution="ch89-ex03-answer" data-mb-for="ch89-ex03">

**89.3 解。** 商中 $q(T)^*$ 可逆，所以 $T^*$ Fredholm。$q(T^*T)=q(T)^*q(T)$ 为正可逆元，存在 $\delta>0$ 使它不小于 $\delta1$。令 $T_t=(1-t)T^*T+t1_H$，$0\le t\le1$。商中
$$
q(T_t)\ge ((1-t)\delta+t)1\ge\min(\delta,1)1>0,
$$
故全程 Fredholm。由连续路径不变性，$\operatorname{ind}_{\mathcal A}(T^*T)=0$。再由乘法公式，$0=\operatorname{ind}_{\mathcal A}(T^*)+\operatorname{ind}_{\mathcal A}(T)$，即二者相反。

</div>

<div data-mb-solution="ch89-ex04-answer" data-mb-for="ch89-ex04">

**89.4 解。** 取 $p=1$ 的单向量块，$T_p=S$。命题 89.4 给 $\operatorname{ind}(S)=-[1]=-1$，$\operatorname{ind}(S^*)=1$（使用复矩阵秩坐标识别 $K_0(\mathbb C)$）。乘法公式随即给出
$$
\operatorname{ind}(S^n)=-n,\qquad
\operatorname{ind}((S^*)^m)=m,\qquad
\operatorname{ind}((S^*)^mS^n)=m-n.
$$
$m$ 或 $n$ 为零时，相应幂为恒等，公式自然包含。最后一式也不要求先决定两份移位是否相互抵消或哪一侧保留缺陷。

</div>

<div data-mb-solution="ch89-ex05-answer" data-mb-for="ch89-ex05">

**89.5 解。** 有限投影矩阵的两个标量分量分别用秩分类，因此 $K_0(\mathbb C\oplus\mathbb C)\cong\mathbb Z^2$，$[p]=(1,0)$、$[q]=(0,1)$。命题 89.4 于是给
$$
\operatorname{ind}(T_p)=(-1,0),\qquad
\operatorname{ind}(T_q)=(0,-1).
$$
由伴随变号和乘法公式，
$$
\operatorname{ind}(T_p^*T_q)=(1,-1).
$$
两分量的指数分别记录第一中心分量和第二中心分量上的移位缺陷，不能以它们的和零来替换有序对本身。

</div>

## 第九十章

<div data-mb-solution="ch90-ex01-answer" data-mb-for="ch90-ex01">

**90.1 解。** 第八十九章已知 $\operatorname{ind}_{\mathcal A}(S)=-[1_\mathcal A]$。故 $\partial_{\mathrm{ind}}([u])=-[1_\mathcal A]$。稳定酉群的乘法对应加法，所以对任意整数 $k$ 有 $[u^k]=k[u]$，因此
$$
\partial_{\mathrm{ind}}([u^k])=-k[1_\mathcal A].
$$
具体地，对 $k\ge0$ 可取 $S^k$ 为提升；若 $k=-m<0$，取 $(S^*)^m$ 为提升，因为在模紧商中 $q(S^*)=q(S)^*=u^{-1}$。$k=0$ 为单位，指数零。

</div>

<div data-mb-solution="ch90-ex02-answer" data-mb-for="ch90-ex02">

**90.2 解。** 选择提升 $U$。它在 $H^m$ 上为酉，因此可逆，指数为零，所以 $\partial_{\mathrm{ind}}([u])=0$。若另有提升 $T$，有 $q^{(m)}(T-U)=0$，即 $T-U$ 模紧。虽然 $T$ 可能不可逆，但它仍 Fredholm，且定理 89.2 给 $\operatorname{ind}_{\mathcal A}(T)=\operatorname{ind}_{\mathcal A}(U)=0$，不会改变商稳定酉类的指数。

</div>

<div data-mb-solution="ch90-ex03-answer" data-mb-for="ch90-ex03">

**90.3 解。** 取 $T\oplus1_{H^r}$，其商像为 $\operatorname{diag}(u,1_r)$。命题 90.1 的块直和公式给
$$
\operatorname{ind}_{\mathcal A}(T\oplus1_{H^r})
=\operatorname{ind}_{\mathcal A}(T)+\operatorname{ind}_{\mathcal A}(1_{H^r})
=\operatorname{ind}_{\mathcal A}(T).
$$
所以补单位矩阵不改变指数。同时定义允许所有 $H^{m+r}$ 按酉坐标重排识别为标准模，这种识别也不改变有限增广所得核类。因此不同大小的稳定代表可合法比较。

</div>

<div data-mb-solution="ch90-ex04-answer" data-mb-for="ch90-ex04">

**90.4 解。** 在含幺代数 $M_m(Q)$ 本身应用命题 76.3：令 $w=u^*v$，$\|1-w\|<2$ 排除谱点 $-1$，所以存在自伴 $h=\arg(w)$ 使 $w=e^{ih}$。商中路径 $\gamma(t)=u e^{ith}$ 是连接 $u,v$ 的范数连续酉路径。引理 90.2 已证明商路径上的指数局部常值，不需要此路径的酉提升。因此它在整个参数区间恒定，两个端点指数相等。等价地，$u,v$ 已在原大小下同伦，定理 90.3 给同一像。

</div>

<div data-mb-solution="ch90-ex05-answer" data-mb-for="ch90-ex05">

**90.5 解。** 两个 $q(T_p),q(T_r)$ 均酉，故 $u$ 是酉元。练习 89.5 已算出
$$
\partial_{\mathrm{ind}}([u])
=\operatorname{ind}_{\mathcal A}(T_p^*T_r)=(1,-1)
$$
在 $K_0(\mathcal A)\cong\mathbb Z^2$ 中。该有序对非零，因此 $[u]$ 不可能为零：若 $[u]=0$，群同态 $\partial_{\mathrm{ind}}$ 必将其映为零。这表明商中并行的两个中心分量能产生不能通过简单加总消去的稳定酉障碍。

</div>

## 第九十一章

<div data-mb-solution="ch91-ex01-answer" data-mb-for="ch91-ex01">

**91.1 解。** 右移 $k$ 次仍是等距算子，故 $V^*V=(S^*)^kS^k=1$，初始缺陷为零。最终投影 $VV^*=S^k(S^*)^k$ 是去掉前 $k$ 个坐标后的投影，所以最终缺陷 $P_k$ 是前 $k$ 个自由坐标的投影，模紧，其像与 $\mathcal A^k$ 酉同构。定理 91.1 给
$$
\operatorname{ind}_{\mathcal A}(S^k)=[0]-[\mathcal A^k]=-k[1_\mathcal A].
$$
这里只直接计算了投影缺陷，没有使用指数乘法公式。

</div>

<div data-mb-solution="ch91-ex02-answer" data-mb-for="ch91-ex02">

**91.2 解。** 因 $P_1$ 自伴且幂等，$V=1-P_1$ 也为自伴投影，所以 $V^*V=VV^*=V$，它是部分等距。两个缺陷均为 $1-V=P_1$，有限坐标投影模紧，故 $V$ Fredholm。两个缺陷像同为 $\mathcal A$，由定理 91.1 得 $\operatorname{ind}_{\mathcal A}(V)=[\mathcal A]-[\mathcal A]=0$。这也是单位的模紧扰动，和第八十九章的扰动不变性一致。

</div>

<div data-mb-solution="ch91-ex03-answer" data-mb-for="ch91-ex03">

**91.3 解。** 记坐标函数为 $a(t)=t$。练习 88.3 给 $h=RR^*$ 的首坐标系数 $1+a^2$，其余为单位，所以 $h^{-1/2}$ 的首坐标系数为 $(1+a^2)^{-1/2}$，其余仍为单位。由命题 91.2，
$$
W((x_1,x_2,\ldots),b)
=\left(((1+a^2)^{-1/2}(ax_1+b),x_2,\ldots),0\right).
$$
其最终缺陷为额外坐标投影，像为 $\mathcal A$。初始缺陷为增广的核投影，像就是 $\{((g,0,\ldots),-ag):g\in\mathcal A\}$，通过 $g=(1+a^2)^{-1/2}c$ 的识别酉同构于 $\mathcal A$。两份缺陷类均为 $[1_\mathcal A]$，差为零。因此即使原算子首坐标的值域不闭，增广后的部分等距仍有明确的缺陷类。

</div>

<div data-mb-solution="ch91-ex04-answer" data-mb-for="ch91-ex04">

**91.4 解。** 令 $p=W^*W,q=Z^*Z$，则二者为互补正交投影；令 $r=WW^*,s=ZZ^*$，也是互补正交投影。部分等距满足 $W=rWp$、$Z=sZq$。于是
$$
W^*Z=W^*rsZ=0,\qquad Z^*W=0;
\qquad
WZ^*=Wp qZ^*=0,\qquad ZW^*=0.
$$
从而 $(W+Z)^*(W+Z)=p+q=1$，$(W+Z)(W+Z)^*=r+s=1$。故 $W+Z$ 为酉。证明同时使用了初始投影互补与最终投影互补；只控制一侧不足以消去所有交叉项。

</div>

<div data-mb-solution="ch91-ex05-answer" data-mb-for="ch91-ex05">

**91.5 解。** 令 $i_1:\mathcal A\to H$ 为首坐标包含，重排酉为 $U(x,a)=Sx+i_1a$。因此 $U^*y=(S^*y,i_1^*y)$。展开得到
$$
UAU^*=STS^*+SBi_1^*+i_1CS^*+i_1Di_1^*.
$$
其余三项均通过有限自由模 $\mathcal A$，是模紧算子（可用该模的单位向量展开为秩一）。所以 $q(UAU^*)=q(S)q(T)q(S)^*$。若 $q(T)$ 酉，则这个商像也为酉，并由定理 76.2 的共轭不变性，它与 $q(T)$ 给出同一个 $K_1(Q)$ 类；无需假设单边右移 $S$ 本身酉，因为 $q(S)$ 已是酉。

</div>

## 第九十二章

<div data-mb-solution="ch92-ex01-answer" data-mb-for="ch92-ex01">

**92.1 解。** 标准坐标按从零起编号，定义 $V_0e_j=e_{2j}$、$V_1e_j=e_{2j+1}$，并逐坐标右模线性延拓。它们保持各自的代数值内积，伴随分别抽取偶、奇坐标，故 $V_i^*V_i=1_H$，两个值域投影 $V_iV_i^*$ 为偶、奇坐标投影，正交且和为 $1_H$。行矩阵 $v=(V_0,V_1)$ 从 $H\oplus H$ 到 $H$，满足 $v^*v=\operatorname{diag}(1,1)$，$vv^*=1$。因此两投影补零后等价，在 $V(L)$ 中得到 $[1]+[1]=[1]$。这给出单位类被无限分量吸收的最简单见证。

</div>

<div data-mb-solution="ch92-ex02-answer" data-mb-for="ch92-ex02">

**92.2 解。** 若有 $v^*v=1$ 且 $vv^*=0$，则由 $C^*$ 恒等式 $\|v\|^2=\|vv^*\|=0$，故 $v=0$，进而 $v^*v=0$。这与非零代数的单位非零矛盾。因此实际投影等价关系不能把单位压成零。定理 92.1 则使用 $V(L)$ 内的吸收式 $[1]+[p]=[1]$，随后在 Grothendieck 群中减去共同的 $[1]$，得到 $[p]=0$。群完备化一般不保留原半群中不同元素的区分，所以实际不等价的投影仍可代表同一群类，二者没有矛盾。

</div>

<div data-mb-solution="ch92-ex03-answer" data-mb-for="ch92-ex03">

**92.3 解。** 若 $x=(x_j)$ 属于可数直和，则 $\sum_j\langle x_j,x_j\rangle$ 范数收敛。由于 $u^*u=1_H$，
$$
\sum_{j=m}^n\langle ux_j,ux_j\rangle
=\sum_{j=m}^n\langle x_j,x_j\rangle.
$$
所以变换后平方和仍收敛，且全范数完全相同。两个不同的列的内积也逐项不变。因此这是有界等距右模映射，逆为逐项 $u^*$，也是它的伴随，故为酉。非零模上的酉范数严格为一；即使重复无穷多次，直和范数由平方和控制，等距保持使范数不增长。

</div>

<div data-mb-solution="ch92-ex04-answer" data-mb-for="ch92-ex04">

**92.4 解。** $K_0(\mathbb C\oplus\mathbb C)\cong\mathbb Z^2$，由两个分量的矩阵秩分别计算。因此推论 92.3 给 $K_1(Q)\cong\mathbb Z^2$。令 $p=(1,0)$、$q=(0,1)$，用命题 89.4 的投影控制移位 $T_p,T_q$，其商酉元的指数分别为 $(-1,0)$、$(0,-1)$。这两个已经构成 $\mathbb Z^2$ 的一组生成元；若需要标准正基，则可取 $q(T_p^*)$、$q(T_q^*)$ 的稳定类（此处前面的 $q(\cdot)$ 为商映射），其指数分别为 $(1,0)$、$(0,1)$。

</div>

<div data-mb-solution="ch92-ex05-answer" data-mb-for="ch92-ex05">

**92.5 解。** 定理 91.1 给
$$
\partial_{\mathrm{ind}}([q(V)])=[(1-V^*V)H]-[(1-VV^*)H],
$$
对 $W$ 的同样公式也成立。由推论 92.3 的同构性，两商酉元的稳定类相等当且仅当右侧的两个形式差相等。如果差相等，只知道商酉元补单位之后存在酉路径关系，不能推出原算子相等；例如 $V=1_H,W=-1_H$ 两者都无缺陷、指数同为零，却是不同的算子。

</div>

## 第九十三章

<div data-mb-solution="ch93-ex01-answer" data-mb-for="ch93-ex01">

**93.1 解。** $C_N$ 的两个支撑块的单位分别为 $P_N$ 与 $1-P_N$，两块之和为 $1_H$。而 $P_N$ 对尾段上的元素 $1-P_N$ 左乘为零，所以并非整个 $C_N$ 的单位。因为
$$
b+\lambda(1-P_N)=b+\lambda(P_{N+1}-P_N)+\lambda(1-P_{N+1}),
$$
在 $C_{N+1}\cong M_{N+1}(\mathcal A)\oplus\mathbb C$ 中其坐标正为 $(\operatorname{diag}(b,\lambda1_\mathcal A),\lambda)$。第一分量增添一个由标量系数指定的坐标，而不是简单补零。

</div>

<div data-mb-solution="ch93-ex02-answer" data-mb-for="ch93-ex02">

**93.2 解。** 当 $\mathcal A=\mathbb C$ 时，$[1_\mathcal A]=1$。一步嵌入的秩坐标为 $(x,k)\mapsto(x+k,k)$，连续两步得到 $(x,k)\mapsto(x+2k,k)$。在第 $N+1$ 阶段对一步嵌入的结果作坐标变换，得到
$$
(x+k-(N+1)k,k)=(x-Nk,k),
$$
正好与在原第 $N$ 阶段的坐标变换一致。因此变换后的递增系统每一步都是恒等，解释了为什么其 K 群可与两个整数坐标识别。

</div>

<div data-mb-solution="ch93-ex03-answer" data-mb-for="ch93-ex03">

**93.3 解。** $M_d(\mathbb C)$ 的稳定投影类由通常矩阵秩分类，故 $K_0(\mathcal A)\cong\mathbb Z$（非零秩一投影给正向生成元）；$K_1(\mathcal A)=0$，因为每个矩阵酉元都有到单位的路径。定理 93.3 给 $K_0(K)\cong\mathbb Z$、$K_1(K)=0$。第一坐标投影 $P_1$ 在第一有限角里对应 $1_\mathcal A$，通常矩阵秩为 $d$，所以在上述坐标下其类是 $d$ 而不是 $1$。若第一有限角中取的是一个 $\mathcal A$ 的秩一投影，其类才是 $1$。

</div>

<div data-mb-solution="ch93-ex04-answer" data-mb-for="ch93-ex04">

**93.4 解。** 酉元在 $H$ 上作用为 $U=\operatorname{diag}(u,1,1,\ldots)$。因 $U-1_H$ 只有第一坐标的一个矩阵元素 $u-1$，属于模紧理想，所以 $U\in K^+$，标量商为单位。在阶段 $C_1\cong\mathcal A\oplus\mathbb C$ 中，它就是 $(u,1)$，因 $K_1(\mathbb C)=0$，类等于 $[u]\in K_1(\mathcal A)$。根据定理 93.3，随阶段嵌入这个第一 K 群类保持不变并给出 $K_1(K)$ 的对应类。而练习 76.5 已通过绕数说明 $[u]\ne0$；所以 $[U]$ 在 $K_1(K)$ 中非零。

</div>

<div data-mb-solution="ch93-ex05-answer" data-mb-for="ch93-ex05">

**93.5 解。** $\mathcal A$ 的两中心分量的稳定投影分别按通常秩分类，故 $K_0(\mathcal A)=\mathbb Z^2$，$[p]=(1,0)$、$[q]=(0,1)$。两分量的有限矩阵酉群都与单位路径连通，故 $K_1(\mathcal A)=0$。定理 93.3 得 $K_0(K)\cong\mathbb Z^2$、$K_1(K)=0$。将 $p,q$ 放入第一有限角时标量坐标为零，所以在定理 93.3 的同构下仍分别对应 $(1,0)$ 与 $(0,1)$。这两个类在不同中心分量上的秩不同，稳定化只增加零块并未混合中心分量，故二者不同。

</div>

## 第九十四章

<div data-mb-solution="ch94-ex01-answer" data-mb-for="ch94-ex01">

**94.1 解。** 取连续函数 $f:\mathbb R\to[0,1]$，$f(t)=\min(1,\max(0,t))$，令 $b=f(h)$。由连续自伴函数演算，$0\le b\le1$；且
$$
q(b)=f(q(h))=f(p)=p,
$$
因为投影的谱只包含零和一，函数在这两点不改变值。$h,b$ 都是同一投影的自伴提升，所以直线段 $(1-t)h+tb$ 的商恒为 $p$，取指数得到单位化酉路径。由定理 94.2，两者给出相同边界类。虽然正收缩提升总能这样取得，它仍未必是投影。

</div>

<div data-mb-solution="ch94-ex02-answer" data-mb-for="ch94-ex02">

**94.2 解。** 若 $h$ 自伴且 $q_m(h)=p$，则 $1_m-h$ 自伴并提升 $1_m-p$。因单位与 $h$ 交换，
$$
\exp(2\pi i(1_m-h))=\exp(2\pi i1_m)\exp(-2\pi ih)
=(\exp(2\pi ih))^*.
$$
稳定酉群中取伴随给相反类，因此 $\partial_{\exp}[1_m-p]=-\partial_{\exp}[p]$。这也与 $\partial_{\exp}[1_m]=0$ 相符，因为单位投影本身可提升为单位。

</div>

<div data-mb-solution="ch94-ex03-answer" data-mb-for="ch94-ex03">

**94.3 解。** 由于 $e=e^*=e^2$，连续函数演算给
$$
\exp(2\pi i e)=(1-e)+e^{2\pi i}e=1.
$$
这是用 $e$ 作自伴提升时得到的酉元，故 $\partial_{\exp}[p]=0$。这里证明的是存在投影提升所推出的零边界必要条件。反向从指数类为零只能说明相应的单位化酉元稳定路径类为零；上述计算没有构造原矩阵大小的投影提升，因此不能自动推出这一更强结论。

</div>

<div data-mb-solution="ch94-ex04-answer" data-mb-for="ch94-ex04">

**94.4 解。** 由两个分量的投影秩和酉矩阵连通性，$K_0(\mathbb C\oplus\mathbb C)\cong\mathbb Z^2$、$K_1(\mathbb C\oplus\mathbb C)=0$。标准模余代数 $Q$ 的指数型边界同构给 $K_0(Q)\cong K_1(\mathcal A)=0$；而模 Fredholm 指数同构给 $K_1(Q)\cong K_0(\mathcal A)\cong\mathbb Z^2$。前者由自伴提升的 $\exp(2\pi i h)$ 构造并结合六项正合列；后者由提升的有限增广核指数（若部分等距则为初始缺陷减去最终缺陷）构造并证明正合，再由乘子 K 群消去得到同构。

</div>

<div data-mb-solution="ch94-ex05-answer" data-mb-for="ch94-ex05">

**94.5 解。** 取自伴提升 $\operatorname{diag}(h,0_r)$。由于复指数作用于块对角矩阵逐块计算，
$$
\exp(2\pi i \operatorname{diag}(h,0_r))
=\operatorname{diag}(\exp(2\pi ih),1_r).
$$
右边只是给原单位化酉元补上单位块，由 $K_1$ 稳定路径等价的定义，与 $\exp(2\pi ih)$ 代表同一个类。因此投影侧补零不改变指数型边界。

</div>

## 第九十五章

<div data-mb-solution="ch95-ex01-answer" data-mb-for="ch95-ex01">

**95.1 解。** 令 $w=x+iy$。有 $|w|^2=1-z^2$。直接相乘，
$$
4p_B^2=
\begin{pmatrix}
(1+z)^2+|w|^2& (1+z)\bar w+\bar w(1-z)\\
w(1+z)+(1-z)w& |w|^2+(1-z)^2
\end{pmatrix}
=2\begin{pmatrix}1+z&\bar w\\w&1-z\end{pmatrix}.
$$
因此 $p_B^2=p_B$，而矩阵显然自伴，迹为一，故秩一。北框架 $F_N=((1+z),w)^{\mathsf T}/\sqrt{2(1+z)}$ 的模长平方为 $((1+z)^2+|w|^2)/(2(1+z))=1$，并且外积 $F_NF_N^*$ 恰为 $p_B$。在北半球 $z\ge0$，分母非零，故连续良定义。

</div>

<div data-mb-solution="ch95-ex02-answer" data-mb-for="ch95-ex02">

**95.2 解。** 若存在这样的全局 $F$，其北、南半球限制都可以当作 $p_B$ 的局部单位框架。在赤道，两份框架完全相同，过渡函数为 $F^*F=1$，绕数为零。但 95.4 节用另一套框架计算得 $c(p_B)=1$，且命题 95.2 证明改换框架不改变绕数。矛盾，因此不存在全局连续单位框架。这不妨碍存在全局连续投影本身，因为投影只规定子空间，并没有选择每点的全局基。

</div>

<div data-mb-solution="ch95-ex03-answer" data-mb-for="ch95-ex03">

**95.3 解。** 两份投影的秩均为一，粘接绕数分别为 $1$ 与 $-1$。直和投影的秩—绕数为 $(2,0)$。常秩二投影（例如 $2\times2$ 单位）具有恒定框架，故也对应 $(2,0)$。由定理 95.3，它们稳定 Murray–von Neumann 等价。因此
$$
[p_B]+[p_{-1}]=2[1]=(2,0)\quad\text{于 }K_0(C(S^2)).
$$
各自的非平凡绕数在相加后正好消去，但单独一份投影仍不是平凡秩一投影。

</div>

<div data-mb-solution="ch95-ex04-answer" data-mb-for="ch95-ex04">

**95.4 解。** 秩—绕数坐标下 $[p_B]=(1,1)$，$[1]=(1,0)$，故形式差为 $(0,1)$，在 $\mathbb Z^2$ 中非零。正部分 $K_0(C(S^2))^+$ 按定义是实际投影的群类。由 95.4 节的分类，实际投影若秩为零，必为零投影，绕数也为零；其他实际投影的秩至少为一。因此 $(0,1)$ 不是正类，虽它与零不同。这是一个不能用某个单一实际投影直接表示的秩零形式差。

</div>

<div data-mb-solution="ch95-ex05-answer" data-mb-for="ch95-ex05">

**95.5 解。** $p_2\oplus p_{-1}$ 的秩为二、绕数为 $2-1=1$；$p_B\oplus1$ 的秩也为二、绕数为 $1+0=1$。二者都对应 $(2,1)$，由定理 95.3 稳定等价。$p_2\oplus p_{-2}$ 则对应 $(2,0)$，虽然与 $p_B\oplus1$ 秩相同，但绕数不同，故它们不稳定等价。这个例子中所有纤维都是二维复空间，而粘接方式仍然区分全局投影类。

</div>

## 第九十六章

<div data-mb-solution="ch96-ex01-answer" data-mb-for="ch96-ex01">

**96.1 解。** 三角不等式给 $\|g_0\|\ge\|f\|-\|g_0-f\|>1-\varepsilon>0$，故可归一化。又
$$
\|g-g_0\|=\left\|\frac{g_0}{\|g_0\|}-g_0\right\|
=|1-\|g_0\||\le\|f-g_0\|<\varepsilon.
$$
因此 $\|g-f\|\le\|g-g_0\|+\|g_0-f\|<2\varepsilon$。特别当 $\varepsilon<1$ 时小于二，两单位向量不可能互为负号，可以通过归一化线性同伦连接它们。

</div>

<div data-mb-solution="ch96-ex02-answer" data-mb-for="ch96-ex02">

**96.2 解。** 因 $\eta=e^{i\theta}\xi$，$q=\eta\eta^*=\xi\xi^*=p$。于是 $w=qp+(1-q)(1-p)=p+(1-p)=1$，$u=1$。但
$$
\lambda=\eta^*u\xi=e^{-i\theta},\qquad
V=(\bar\lambda q+1-q)u=e^{i\theta}p+1-p.
$$
确实 $V\xi=e^{i\theta}\xi=\eta$，而单纯的投影共轭取 $u=1$ 时只把一维像保持为同一个子空间，具体向量仍为 $\xi$，未必等于 $\eta$。这个例子恰说明额外相位修正的必要性。

</div>

<div data-mb-solution="ch96-ex03-answer" data-mb-for="ch96-ex03">

**96.3 解。** 全局辐角可直接取 $h(x,y,z)=\pi z$，连续且 $e^{ih}=f$。故 $f_t(x,y,z)=e^{i(1-t)\pi z}$，$0\le t\le1$，给出从 $f$ 到恒等单位的路径。若北、南半球采用不同连续辐角 $h_N,h_S$，在赤道上因为 $e^{ih_N}=e^{ih_S}=1$，各值都是 $2\pi$ 的整数倍；赤道连通使差 $h_N-h_S$ 恒为 $2\pi k$。将 $h_S$ 加上这个常数就取得赤道一致，拼成全局辐角。

</div>

<div data-mb-solution="ch96-ex04-answer" data-mb-for="ch96-ex04">

**96.4 解。** $p_B$ 自伴幂等，故 $U^*=U$ 且 $U^2=4p_B^2-4p_B+1=1$，所以是酉矩阵函数。取自伴投影 $1-p_B$，定义
$$
U_t=\exp(i\pi(1-t)(1-p_B)),\qquad0\le t\le1.
$$
$t=0$ 时由投影函数演算得到 $p_B-(1-p_B)=2p_B-1$，$t=1$ 时为单位；全过程酉且范数连续。因此 $U$ 的酉路径类为零。但是 $p_B$ 的秩—绕数为 $(1,1)$，常秩一投影为 $(1,0)$，并非同一个 K0 类。酉元同伦的零类不强制其构造中使用的两个投影也等价。

</div>

<div data-mb-solution="ch96-ex05-answer" data-mb-for="ch96-ex05">

**96.5 解。** $A$ 处处可逆且球面紧，$\det A$ 连续不为零，逆矩阵函数 $A^{-1}$ 由连续伴随矩阵公式得到连续，故 $A$ 为 $M_n(C(S^2))$ 的可逆元。由定理 76.5，$A_t=A(A^*A)^{-t/2}$ 是从 $A$ 到其酉极因子 $A(A^*A)^{-1/2}$ 的连续可逆路径。定理 96.5 再将该酉矩阵函数连接到恒等矩阵；连接的第二段当然也属于可逆元。拼接两段即得结论。

</div>

## 第九十七章

<div data-mb-solution="ch97-ex01-answer" data-mb-for="ch97-ex01">

**97.1 解。** 令 $t=-\cot(\theta/2)$，则把分子分母同乘 $-\sin(\theta/2)$ 得
$$
\frac{t-i}{t+i}
=\frac{\cos(\theta/2)+i\sin(\theta/2)}
{\cos(\theta/2)-i\sin(\theta/2)}
=e^{i\theta}.
$$
随着 $\theta$ 从 $0$ 增至 $2\pi$，$t$ 从 $-\infty$ 增至 $+\infty$。故 $z(t)^k=e^{ik\theta}$ 的绕数是 $k$ 对任意整数成立，负数给反向绕行，零给常单位。通过 97.2 节的同构，这正是 $K_1(C_0(\mathbb R))$ 中与生成元 $[z]$ 的 $k$ 倍对应的类。

</div>

<div data-mb-solution="ch97-ex02-answer" data-mb-for="ch97-ex02">

**97.2 解。** 代入球面坐标 $s_3=(|w|^2-1)/(1+|w|^2)$、$s_1+is_2=2w/(1+|w|^2)$，得到
$$
P(w)=\frac1{1+|w|^2}\begin{pmatrix}|w|^2&\bar w\\w&1\end{pmatrix}
$$
以及
$$
P(w)-P_\infty=\frac1{1+|w|^2}\begin{pmatrix}-1&\bar w\\w&1\end{pmatrix}.
$$
所有对角元素的绝对值为 $1/(1+|w|^2)\to0$，非对角元素的绝对值为 $|w|/(1+|w|^2)\to0$，故各元素连续并在无穷远消失，即 $P-P_\infty\in M_2(C_0(\mathbb R^2))$。有限矩阵的范数也随之趋零。

</div>

<div data-mb-solution="ch97-ex03-answer" data-mb-for="ch97-ex03">

**97.3 解。** 交换 $w,\bar w$ 后，球面投影公式中 $s_1+i s_2$ 变成 $s_1-i s_2$（第三坐标不变），对应第九十五章的绕数族 $k=-1$。在赤道，原来两个框架的过渡相位为 $e^{i\theta}$，现在变为 $e^{-i\theta}$，所以秩—绕数类为 $(1,-1)$。无穷远投影仍为 $P_\infty$，类为 $(1,0)$。因此
$$
[P_-]-[P_\infty]=(0,-1)=-\beta_2.
$$
这一符号来自固定的赤道方向约定，而不是矩阵秩的改变。

</div>

<div data-mb-solution="ch97-ex04-answer" data-mb-for="ch97-ex04">

**97.4 解。** 取 $j:\mathbb C\to C(S^2)$ 为 $j(\lambda)(s)=\lambda$，这是含幺星同态，在北极取值给 $\epsilon(j(\lambda))=\lambda$。因此常数单位类 $(1,0)$ 的整数倍恰为标量分量。任意 $(r,k)$（$r,k$ 为整数）分解为
$$
(r,k)=r[1]+k\beta_2=r(1,0)+k(0,1).
$$
取值映射只读秩坐标，所以第二项在核中，且这两个分量交集为零。这正是命题 97.1 的分裂在此具体情形的表达。

</div>

<div data-mb-solution="ch97-ex05-answer" data-mb-for="ch97-ex05">

**97.5 解。** 命题 97.2 已证明任何 $M_n(C_0(\mathbb R^2))$ 投影都为零：连续投影的秩在连通平面上恒定，而无穷远处范数小于一迫使某处投影为零，继而整个投影为零。若 $\beta_2$ 来自此类实际投影，只能为零；但它的紧化球面坐标为 $(0,1)$，显然非零。这里没有 K 理论的矛盾，因为非含幺代数的 $K_0$ 以单位化群的标量核定义，元素可由两个在无穷远具有相同非零投影值的单位化投影之差给出。$\beta_2$ 正是这种元素，而不是由消失于无穷远的单个非零投影给出的类。

</div>

## 第九十八章

<div data-mb-solution="ch98-ex01-answer" data-mb-for="ch98-ex01">

**98.1 解。** 对标准列基 $e_1,\ldots,e_m$，任取 $x\in\mathcal A^m$ 有 $x=\sum_i e_i\langle e_i,x\rangle$。因此
$$
Bx=\sum_i(Be_i)\langle e_i,x\rangle,
\qquad B=\sum_i\theta_{Be_i,e_i},
$$
实际为有限秩一和，所以模紧。反方向任取 $T\in\mathcal L(F,E)$，其伴随 $T^*$ 是从有限列模 $E$ 到 $F$ 的算子，已知模紧；再利用命题 98.1 的伴随性质，$T$ 也模紧。$m=0$ 时均为零映射，结论成立。

</div>

<div data-mb-solution="ch98-ex02-answer" data-mb-for="ch98-ex02">

**98.2 解。** 有限生成投射模的恒等算子模紧，故任意 $T$ 取参数逆零便满足 $0T-1_E$、$T0-1_F$ 模紧，因此 Fredholm。又 $T=T1_E$ 本身模紧，所以由定理 98.3，指数与零算子相同。对零算子选 $F$ 的有限 Parseval 框架 $(\eta_i)_{i=1}^m$，令 $B:\mathcal A^m\to F$ 为生成行，满足 $BB^*=1_F$。于是 $(0,B)$ 满射，核为 $E\oplus\ker B$。又 $B^*B$ 为投影，$\mathcal A^m\cong F\oplus\ker B$（由 $B$ 限制到 $B^*F$ 后酉同构），故
$$
\operatorname{ind}(T)=[E]+[\ker B]-[\mathcal A^m]=[E]-[F].
$$
若 $F=0$，取空增广，仍得到同式。

</div>

<div data-mb-solution="ch98-ex03-answer" data-mb-for="ch98-ex03">

**98.3 解。** 取 $S:F\to E$ 为 $(x,a)\mapsto x$，它正是 $T^*$，有 $ST=1_E$、$TS=\operatorname{diag}(1_E,0)$。所以 $TS-1_F$ 等于额外有限自由模投影的负值，模紧，故 Fredholm。以 $B:\mathcal A^m\to F$、$Ba=(0,a)$ 作增广，得到 $R=(T,B):(x,a)\mapsto(x,a)$，它本身是酉同构，所以核为零。因此 $\operatorname{ind}(T)=-[\mathcal A^m]$。其负号表示多出的有限目标坐标。

</div>

<div data-mb-solution="ch98-ex04-answer" data-mb-for="ch98-ex04">

**98.4 解。** 以 $V^*$ 作参数逆，有 $V^*V=1_E$，且 $VV^*-1_F$ 模紧，所以 Fredholm。令 $q=1_F-VV^*$，它是模紧投影，故 $qF$ 有限生成投射。选其有限 Parseval 框架 $(x_i)_{i=1}^m$，令 $B:\mathcal A^m\to qF\subset F$ 为对应生成行，有 $BB^*=q$。于是 $R=(V,B)$ 满射，因为 $RR^*=VV^*+q=1_F$。两个值域正交且 $V$ 单射，故 $\ker R\cong\ker B$（第一分量必须为零）。又 $\mathcal A^m\cong qF\oplus\ker B$，得到
$$
\operatorname{ind}(V)=[\ker B]-[\mathcal A^m]=-[qF].
$$
当 $q=0$ 时可选空增广，结果为零。

</div>

<div data-mb-solution="ch98-ex05-answer" data-mb-for="ch98-ex05">

**98.5 解。** 从 $0$ 到 $E$ 的唯一映射为零，所以参数逆检验为 $0-1_E\in\mathcal K(E)$ 以及零目标上的恒等算子（等于零）模紧。故 $0_E:E\to0$ Fredholm 当且仅当 $1_E$ 模紧，由命题 74.2 恰为 $E$ 有限生成投射。此时空增广已满射到零模，核为 $E$，所以 $\operatorname{ind}(0_E)=[E]$。若源、目标都是标准无限列模，则两个恒等算子都不模紧，零算子无参数逆，故不 Fredholm。这些结论针对不同源目标的模紧理想，并不冲突。

</div>

## 第九十九章

<div data-mb-solution="ch99-ex01-answer" data-mb-for="ch99-ex01">

**99.1 解。** 记双边右移为 $U$。当 $k\ge0$ 时，坐标函数 $z^k$ 的表示为 $U^k$，压缩到非负坐标后为单边右移 $S^k$；当 $k=-m<0$ 时，压缩 $U^{-m}$ 后为 $(S^*)^m$。由第八十九章的指数公式，前者指数为 $-k$，后者为 $m=-k$。故对所有整数 $k$，奇模配对 $[z^k]\mapsto-k$，尤其绕数生成元 $[z]$ 的配对值为负一。

</div>

<div data-mb-solution="ch99-ex02-answer" data-mb-for="ch99-ex02">

**99.2 解。** $P$ 为模紧投影时，由命题 88.3，$P E$ 有限生成投射，有限份直和 $P_nE^n\cong(PE)^n$ 也有限生成投射。任意商酉代表 $u$ 的压缩是同一个有限投射模到自身的算子。因此由练习 98.2，其指数为
$$
[P_nE^n]-[P_nE^n]=0.
$$
所以每个稳定酉类的配对都为零。事实上此时交换子条件也自动满足，因模紧算子构成双边理想。

</div>

<div data-mb-solution="ch99-ex03-answer" data-mb-for="ch99-ex03">

**99.3 解。** 对 $p=0$，两侧压缩模都为零，压缩算子为零模上的唯一算子，指数为零。对 $p=1_\mathcal C$，因两表示含幺，压缩投影分别为 $1_{E_0}$ 和 $1_{E_1}$，压缩就是 $V:E_0\to E_1$ 本身，因此配对值为 $\operatorname{ind}_{\mathcal A}(V)$。原 $V$ 的 Fredholm 性由 $V^*$ 作为参数逆给出。这说明单位类的偶配对记录的是原准酉算子的跨模指数，而没有额外的压缩障碍。

</div>

<div data-mb-solution="ch99-ex04-answer" data-mb-for="ch99-ex04">

**99.4 解。** $V^*V-1=VV^*-1=0$，且 $V\rho(c)-\rho(c)V=0$，因此所有偶数据条件都成立。任取投影 $p$，两压缩投影相同，为 $P=\rho^{(n)}(p)$；压缩 $V_p$ 就是 $PE^n$ 的恒等算子。恒等为可逆算子，取空增广即可，其指数为零。于是每个投影类映到零，对投影形式差也为零，整个偶配对是零同态。

</div>

<div data-mb-solution="ch99-ex05-answer" data-mb-for="ch99-ex05">

**99.5 解。** 两个表示分别读取第一与第二中心分量，而 $V=0$，所以压缩后的零算子指数由源维数减去目标维数给出。投影 $(1,0)$ 的源维数为一、目标为零，配对为 $1$；$(0,1)$ 的配对为 $-1$。单位 $(1,1)$ 两侧维数均为一，故值为零。一般矩阵投影 $p=(p_0,p_1)$ 的配对值为 $\operatorname{rank}p_0-\operatorname{rank}p_1$，所以在 $K_0(\mathcal C)\cong\mathbb Z^2$ 的秩坐标 $(a,b)$ 中，整个指标同态为 $(a,b)\mapsto a-b$。例如 $(1,-1)$ 的值为二，不可仅由两个分量的秩和得到。

</div>

## 第一百章

<div data-mb-solution="ch100-ex01-answer" data-mb-for="ch100-ex01">

**100.1 解。** 对 $F=2P-1$，商中相位投影为 $p=q(P)$。圆周坐标的表示为双边右移 $U$，相应商酉元 $w_u=pq(U)+1-p$ 的一个提升是
$$
T=PUP+1-P .
$$
在 $P E\oplus(1-P)E$ 的正交分解中，$T$ 为单边右移 $S$ 与恒等算子的直和。依第九十九章 Hardy 例子的移位指数和跨模指数直和公式，得 $\operatorname{ind}(T)=-1+0=-1$。所以定理 100.2 的配对恰是原 Hardy 投影压缩的整数 $-1$。

</div>

<div data-mb-solution="ch100-ex02-answer" data-mb-for="ch100-ex02">

**100.2 解。** $G=(F+F^*)/2$ 自伴，并且 $G-F=(F^*-F)/2$ 模紧。于是 $q(G)=q(F)$，所以 $q(G)^2=1$、$[q(G),q(\rho(c))]=0$，即 $G^2-1,[G,\rho(c)]$ 都模紧；自伴条件更是严格成立。因此 $G$ 满足全部有界相位条件。它与 $F$ 的商相位投影相同，故对任何矩阵酉元得出的 $w_u$ 完全一致，进而所有配对相同。这里并没有把 $G$ 升级成真正的自伴酉元。

</div>

<div data-mb-solution="ch100-ex03-answer" data-mb-for="ch100-ex03">

**100.3 解。** 原投影为 $p=(1+q(F))/2$，负相位给 $1-p$。略去矩阵大小下标，令 $W=\bar\rho^{(n)}(u)$，则两相位给
$$
w_u=pW+(1-p),\qquad w'_u=(1-p)W+p.
$$
由于 $p$ 与 $W$ 交换，$w_uw'_u=W$。稳定酉类的乘法公式及 $\partial_{\mathrm{ind}}$ 的加法性于是给
$$
\partial_{\mathrm{ind}}([w'_u])
=-\partial_{\mathrm{ind}}([w_u])+\partial_{\mathrm{ind}}([W]).
$$
而 $W=q^{(n)}(\rho^{(n)}(u))$ 有实际酉提升，故 $\partial_{\mathrm{ind}}([W])=0$。因此负相位的配对恰好是原配对的负值。

</div>

<div data-mb-solution="ch100-ex04-answer" data-mb-for="ch100-ex04">

**100.4 解。** 令 $\widetilde V=V+K$。展开
$$
\widetilde V^*\widetilde V-1=(V^*V-1)+V^*K+K^*V+K^*K ,
$$
每一项模紧；$\widetilde V\widetilde V^*-1$ 同理。交织误差增加项为 $K\rho_0(c)-\rho_1(c)K$，也模紧。故仍为偶数据。对固定投影 $p$ 及压缩投影 $P,Q$，新旧跨模压缩之差为 $QK_nP$ 的限制，模紧。所以由第九十八章紧扰动不变性，两个压缩的指数相同，对所有投影类以及形式差的配对一致。

</div>

<div data-mb-solution="ch100-ex05-answer" data-mb-for="ch100-ex05">

**100.5 解。** 若 $q(F)=1$，则 $p=1$，所以 $w_u=\bar\rho^{(n)}(u)$；它有原算子代数中的酉提升 $\rho^{(n)}(u)$，故指数为零。若 $q(F)=-1$，则 $p=0$，所以 $w_u=1_n$，直接也给零指数。因此两种极端相位对应的配对同态都是零。原算子未必实际等于 $\pm1$；只要商相位有此形式，结论便成立。

</div>

## 第一百零一章

<div data-mb-solution="ch101-ex01-answer" data-mb-for="ch101-ex01">

**101.1 解。** $E=pB$ 是非零有限投射模，投影 $p=(0,1)$。由命题 101.2，$E_\psi\cong\psi(p)D$。由于 $\psi(p)=0$，得到 $E_\psi=0$。也可直接看 $\langle x\otimes1,x\otimes1\rangle_D=\psi(\langle x,x\rangle_B)=0$ 对每个 $x$ 成立，所有纯张量均在零范数子模中。于是原模的非零恒等算子扩张为零算子，范数从一变为零，说明在 $\psi$ 非忠实时，扩张映射只保证收缩而不保证等距。

</div>

<div data-mb-solution="ch101-ex02-answer" data-mb-for="ch101-ex02">

**101.2 解。** 扩张秩一算子在纯张量上的作用为
$$
(\theta_{x,y})_\psi(z\otimes d)
=x\langle y,z\rangle\otimes d
=x\otimes\psi(\langle y,z\rangle)d.
$$
另一方面，$\langle y\otimes1,z\otimes d\rangle_D=\psi(\langle y,z\rangle)d$，所以右边等于 $\theta_{x\otimes1,y\otimes1}(z\otimes d)$。两边有界且纯张量线性张成稠密，故恒等式成立。若 $K$ 由有限秩一和 $K_n$ 范数逼近，那么 $(K_n)_\psi$ 是有限秩一和，扩张的收缩性给 $\|(K-K_n)_\psi\|\le\|K-K_n\|\to0$。所以 $K_\psi$ 模紧。

</div>

<div data-mb-solution="ch101-ex03-answer" data-mb-for="ch101-ex03">

**101.3 解。** 在有限块的标准列扩张识别下，$D_p$ 的逐块左乘变为逐块左乘 $\psi^{(n)}(p)$；右移 $S$ 则只涉及坐标索引，与基础代数无关，因而仍扩张为相同的右移。故
$$
(T_p)_\psi=S D_{\psi^{(n)}(p)}+(1-D_{\psi^{(n)}(p)})=T_{\psi^{(n)}(p)}.
$$
它的初始缺陷为零，最终缺陷是首块投影 $\psi^{(n)}(p)$，故由命题 89.4 指数为 $-[\psi^{(n)}(p)]$。这又恰等于 $\psi_*(-[p])$，与定理 101.3 一致。若 $\psi^{(n)}(p)=0$，扩张算子成为恒等，指数自然为零。

</div>

<div data-mb-solution="ch101-ex04-answer" data-mb-for="ch101-ex04">

**101.4 解。** $\alpha$ 把圆周坐标函数 $u$ 送到 $u^r$。拉回后用于压缩的酉表示就是原 Hardy 表示中的双边移位的 $r$ 次幂；其非负坐标压缩为 $S^r$。由练习 99.1，指标配对为 $-r$。也可直接利用命题 101.4 的逆变公式，
$$
\langle[u],\alpha^*\mathscr D\rangle
=\langle[u^r],\mathscr D\rangle=-r.
$$
这一变化发生在被表示的代数端，不是对模的基础代数进行扩张。

</div>

<div data-mb-solution="ch101-ex05-answer" data-mb-for="ch101-ex05">

**101.5 解。** 对 $\rho(c)=\operatorname{diag}(\rho_0(c),\rho_1(c))$ 与所给 $F$，直接相乘得
$$
F^2-1=
\begin{pmatrix}V^*V-1_{E_0}&0\\0&VV^*-1_{E_1}\end{pmatrix},
$$
并且
$$
[F,\rho(c)]=
\begin{pmatrix}
0&V^*\rho_1(c)-\rho_0(c)V^*\\
V\rho_0(c)-\rho_1(c)V&0
\end{pmatrix}.
$$
若这些算子模紧，则逐块压缩仍模紧，前者给出 $V^*V-1$、$VV^*-1$ 模紧，后者的左下块给 $V\rho_0(c)-\rho_1(c)V$ 模紧，正是偶数据定义。右上块条件也可由左下块在 $c^*$ 处取伴随推出（相差负号不影响模紧性）。反过来这些偶条件也保证两个块矩阵模紧，因为有限块嵌入保持各秩一算子及其范数闭包。

</div>

## 第一百零二章

<div data-mb-solution="ch102-ex01-answer" data-mb-for="ch102-ex01">

**102.1 解。** 令 $A=(F+F^*)/2$、$K=A-F=(F^*-F)/2\in\mathcal K(E)$。取 $F_t=F+tK$，$0\le t\le1$，范数连续。则 $F_t-F_t^*$ 仍模紧；$F_t^2-1=(F^2-1)+t(FK+KF)+t^2K^2$ 模紧；$[F_t,\rho(c)]=[F,\rho(c)]+t[K,\rho(c)]$ 同样模紧。表示可固定不变，故这是从原 $F$ 到其自伴部分的允许同伦，并不要求途中实际自伴。

</div>

<div data-mb-solution="ch102-ex02-answer" data-mb-for="ch102-ex02">

**102.2 解。** 写 $a=\cos t,b=\sin t$，于是
$$
\begin{aligned}
\begin{pmatrix}aF&b1\\b1&-aF\end{pmatrix}^2
&=\begin{pmatrix}a^2F^2+b^21&abF-abF\\abF-abF&b^21+a^2F^2\end{pmatrix}\\
&=1+a^2\operatorname{diag}(F^2-1,F^2-1).
\end{aligned}
$$
相同表示的块对角矩阵与两个非对角单位块交换，所以
$$
[F_t,\rho(c)\oplus\rho(c)]
=\begin{pmatrix}a[F,\rho(c)]&0\\0&-a[F,\rho(c)]\end{pmatrix}.
$$
再直接取伴随，$F_t-F_t^*$ 只有对角项 $a(F-F^*)$ 与其负值。这三类误差都是模紧，故整条旋转合法。

</div>

<div data-mb-solution="ch102-ex03-answer" data-mb-for="ch102-ex03">

**102.3 解。** 设 $a=\cos t,b=\sin t$，则 $T_t^*$ 从 $E_1\oplus E_0$ 映回 $E_0\oplus E_1$，矩阵为
$$
T_t^*=\begin{pmatrix}aV^*&b1_{E_0}\\-b1_{E_1}&aV\end{pmatrix}.
$$
乘回 $T_t$，两个对角块分别为 $a^2V^*V+b^21_{E_0}$ 和 $b^21_{E_1}+a^2VV^*$；第一行第二列为 $-abV^*+abV^*=0$，另一非对角块同理。终点 $T_{\pi/2}(x,y)=(-y,x)$，它把源表示 $(\rho_0(c)x,\rho_1(c)y)$ 送到 $(-\rho_1(c)y,\rho_0(c)x)$，这恰是目标表示作用于 $(-y,x)$。因此终点是精确交织的酉同构。

</div>

<div data-mb-solution="ch102-ex04-answer" data-mb-for="ch102-ex04">

**102.4 解。** 有限生成投射给 $1_E\in\mathcal K(E)$。取 $V_t=t1_E$，$0\le t\le1$，则
$$
V_t^*V_t-1_E=V_tV_t^*-1_E=(t^2-1)1_E
$$
模紧，且 $V_t\rho(c)-\rho(c)V_t=0$。这是允许的固定模同伦，起点为零算子，终点为精确交织的单位酉元，故退化。有限投射条件用于恒等算子模紧；在标准无限列模上，$t<1$ 时非零倍数的恒等并不模紧，该同伦就不满足准酉条件。

</div>

<div data-mb-solution="ch102-ex05-answer" data-mb-for="ch102-ex05">

**102.5 解。** $V^*V-1_{E_0}$ 模紧，所以 $V^*V$ 为 Fredholm 且是单位的模紧扰动。由指数稳定性，其指数为零。再用跨模乘法公式，
$$
0=\operatorname{ind}(V^*V)=\operatorname{ind}(V^*)+\operatorname{ind}(V),
$$
即所求变号。对偶配对压缩同样成立，因为交换后的压缩正是原压缩的伴随。因此偶型交换分次这一实际循环逆元在指标配对下也恰对应加法逆元。

</div>

## 第一百零三章

<div data-mb-solution="ch103-ex01-answer" data-mb-for="ch103-ex01">

**103.1 解。** 复数代数的第零 K 群按有限矩阵秩分类为 $\mathbb Z$，第一 K 群为零（所有复酉矩阵都可连接到单位）。因此定理 103.2 与 103.4 给
$$
\mathfrak F_0(\mathbb C,\mathbb C)\cong\mathbb Z,\qquad
\mathfrak F_1(\mathbb C,\mathbb C)=0.
$$
偶型生成代表可取 $(\mathbb C,0,0)$，其指数为 $[\mathbb C]-0=1$；交换两个模得到负生成元。奇型在所定义的循环等价下没有非零类。

</div>

<div data-mb-solution="ch103-ex02-answer" data-mb-for="ch103-ex02">

**103.2 解。** $F^*=F$ 且 $F^2=4P^2-4P+1=1$，标量乘法与它精确交换，所以为退化数据。对应商投影是 $(1+q(F))/2=q(P)$，这是原乘子代数的实际投影 $P$ 的像。由 $K_0(L)=0$，其投影类映入 $K_0(Q)$ 仍为零。若为了构造 $\chi$ 再加入退化标准分量，新增的单位投影类也由乘子代数提升而为零，因此结果一致。

</div>

<div data-mb-solution="ch103-ex03-answer" data-mb-for="ch103-ex03">

**103.3 解。** 原商投影为 $(1+q(F))/2$。给它补单位块，对应于相位补上一个商值为 $+1$ 的恒等算子，所以可以直接加入退化奇数据 $(H_B,1)$。给它补零块，则对应在相位中补 $-1$，可直接加入 $(H_B,-1)$，同样为退化。在标量表示下这两个算子都是实际自伴酉并精确交换表示，添加退化分量不改变循环类。这正是定理 103.4 中稳定投影等价可转化为循环等价的关键。

</div>

<div data-mb-solution="ch103-ex04-answer" data-mb-for="ch103-ex04">

**103.4 解。** 对有限投射源目标，零算子的指标由练习 98.2 为 $[P]-[Q]$；另一个同理为 $[P']-[Q']$。若循环同类，则指数映射良定义给两差相同。反过来若两差相同，由定理 103.2 指数映射为单射，两循环必同类。或者用该定理中的逆映射 $\kappa$，两循环分别为 $\kappa([P]-[Q])$ 和 $\kappa([P']-[Q'])$，因差相同类也相同。这里不要求投影幺半群本身具有消去律，等价只比较群完备化中的差。

</div>

<div data-mb-solution="ch103-ex05-answer" data-mb-for="ch103-ex05">

**103.5 解。** 圆周代数的两个 K 群均为整数群，第零 K 群用秩坐标，第一 K 群用绕数坐标。因此
$$
\mathfrak F_0(\mathbb C,C(\mathbb T))\cong\mathbb Z,\qquad
\mathfrak F_1(\mathbb C,C(\mathbb T))\cong\mathbb Z.
$$
偶型的正生成元为 $(B,0,0)$。对奇型，取 $K_1(B)$ 的绕数一生成元，经推论 94.3 的余代数指数型边界同构的逆，得到 $K_0(Q)$ 的一个生成类。将它表示为两个有限矩阵投影类之差，分别选自伴提升 $h_p,h_q$，产生相位 $2h_p-1,2h_q-1$；在循环群中取第一类减去第二类（用负相位实现逆元），就是相应的奇型生成类。这里虽未写出具体提升的系数，但满射及同构已经证明了所述生成类的存在与非零性。

</div>

## 第一百零四章

<div data-mb-solution="ch104-ex01-answer" data-mb-for="ch104-ex01">

**104.1 解。** $P=1,Q=1-P_1$ 时，$T_{P,Q}=Q:H_B\to(1-P_1)H_B$ 满射，核为首坐标 $P_1H_B\cong B$。故 $\mathrm{ec}(P,Q)=[1_B]$。交换后 $T_{Q,P}$ 为包含 $(1-P_1)H_B\to H_B$，是等距模 Fredholm 算子，最终缺陷 $P_1$，由练习 98.4 得指数 $-[1_B]$。也可直接应用相对指数反对称性得到后者。

</div>

<div data-mb-solution="ch104-ex02-answer" data-mb-for="ch104-ex02">

**104.2 解。** 由于投影嵌套，$Q-R=Q(P-R)Q$、$P-Q=(1-Q)(P-R)(1-Q)$，故两差为模紧投影。它们正交且和为 $P-R$，所以实际像模正交直和分解为
$$
(P-R)E=(P-Q)E\oplus(Q-R)E .
$$
由命题 104.2 的嵌套投影公式，左侧的类是 $\mathrm{ec}(P,R)$，右侧两个分量的类分别为 $\mathrm{ec}(P,Q)$ 与 $\mathrm{ec}(Q,R)$。投射模的直接和对应投影类加法，故得到所求等式。这里不需要对无限的 $PE$ 或 $RE$ 本身指定有限类。

</div>

<div data-mb-solution="ch104-ex03-answer" data-mb-for="ch104-ex03">

**104.3 解。** $P,Q$ 的矩阵分别为 $\operatorname{diag}(1,0)$ 与 $\operatorname{diag}(0,1)$，所以 $QP=0$。压缩算子从一维源 $PE$ 到一维目标 $QE$，为零映射。二者均是有限投射，故指数为 $1-1=0$。但 $P\ne Q$，且 $\|P-Q\|=\|\operatorname{diag}(1,-1)\|=1$，并不小于一。由此相对指数零并不能推出投影相同或小范数距离。

</div>

<div data-mb-solution="ch104-ex04-answer" data-mb-for="ch104-ex04">

**104.4 解。** 若 $P=Q$，由 $Q(1-Q)=0$，
$$
\begin{pmatrix}Q&1-Q\\1-Q&Q\end{pmatrix}
\begin{pmatrix}Q&0\\0&1-Q\end{pmatrix}
\begin{pmatrix}Q&1-Q\\1-Q&Q\end{pmatrix}
=\begin{pmatrix}Q+(1-Q)&0\\0&0\end{pmatrix}
=r_0.
$$
所以 $e=r_0$，其差类严格为零。压缩 $QP=PP=P$ 在 $PH$ 上为单位，亦具有零指数，二者相符。

</div>

<div data-mb-solution="ch104-ex05-answer" data-mb-for="ch104-ex05">

**104.5 解。** 因 $\langle e_1p,e_1p\rangle=p$ 且 $p^2=p^*=p$，秩一算子 $\theta_{e_1p,e_1p}$ 是正交投影。它的像为首坐标的 $pB$，故 $Q$ 也是投影且 $Q\le P$，$P-Q$ 模紧。由命题 104.2，
$$
\mathrm{ec}(P,Q)=[pB]=[p]=(1,0)
$$
在 $K_0(B)\cong\mathbb Z^2$ 的两个分量秩坐标中成立。被删除的只是第一中心分量上的一个自由秩一坐标，而非两个中心分量各一个。

</div>

## 第一百零五章

<div data-mb-solution="ch105-ex01-answer" data-mb-for="ch105-ex01">

**105.1 解。** 两映射都是含幺星同态，因为 $P$ 与 $1-P$ 是互补正交投影；差 $\rho_0(a,b)-\rho_1(a,b)=(a-b)P$ 模紧，故为拟同态。第一中心投影 $(1,0)$ 的两像为 $P,0$，由命题 104.2 得 $d_0([(1,0)])=[PH]$。第二中心投影 $(0,1)$ 的两像为 $1-P,1$，由同一命题及反对称性得到 $d_0([(0,1)])=-[PH]$。总单位的两像均为 $1$，故 $d_0([(1,1)])=0$。这也与两个中心类相加得到总单位相符。

</div>

<div data-mb-solution="ch105-ex02-answer" data-mb-for="ch105-ex02">

**105.2 解。** $U$ 是酉元且 $U-1_H$ 仅在首坐标有乘以 $z-1$ 的项，模紧。所以 $q(U)=1_Q$，其中 $q$ 为模紧商映射。连续函数演算与星同态相容，故对任意 $f\in C(\mathbb T)$，
$$
q(\rho_0(f))=f(1)1_Q=q(\rho_1(f)).
$$
两表示之差遂模紧。对坐标酉元 $z$，有 $w_z=\rho_0(z)\rho_1(z)^*=U$，它在紧单位化的第一有限角中对应 $(z,1)$。按定理 93.3 的同构，其 $K_1(K)$ 类对应于 $K_1(B)$ 中圆周坐标 $[z]$，即绕数一的生成类。因此 $d_1([z])=[z]$（在此以各自 K1 的绕数坐标识别），为非零。

</div>

<div data-mb-solution="ch105-ex03-answer" data-mb-for="ch105-ex03">

**105.3 解。** 对同一矩阵酉代表 $u$，令 $U_i=\rho_i^{(n)}(u)$。因
$$
(U_0U_1^*)(U_1U_0^*)=1_n,
$$
所以在紧单位化的稳定酉类中两因子互逆，$d_1^{01}([u])+d_1^{10}([u])=0$。对投影 $p$，设两像为 $P_0,P_1$，相对加法给
$$
\mathrm{ec}(P_0,P_1)+\mathrm{ec}(P_1,P_0)
=\mathrm{ec}(P_0,P_0)=0.
$$
因此在第零 K 群的每个投影类上和为零，对其形式差也为零。

</div>

<div data-mb-solution="ch105-ex04-answer" data-mb-for="ch105-ex04">

**105.4 解。** 令 $C_t$ 为命题 76.1 的标量块旋转，取
$$
R_t=\operatorname{diag}(W,1_n)C_t\operatorname{diag}(W^*,1_n)C_t^*.
$$
这给乘子矩阵代数中的范数连续酉路径，从 $1_{2n}$ 到 $\operatorname{diag}(W,W^*)$。共轭后的路径满足
$$
R_t\operatorname{diag}(v,1_n)R_t^*-1_{2n}
=R_t\operatorname{diag}(v-1_n,0)R_t^*\in M_{2n}(K),
$$
因为 $v-1_n$ 模紧且模紧算子构成双边理想。因此每个共轭酉元均为 $M_{2n}(K^+)$ 中标量部分为单位的酉元。该路径的两端是 $\operatorname{diag}(v,1)$、$\operatorname{diag}(WvW^*,1)$，故它证明了在紧理想 K1 上的相等，而非仅在乘子代数的 K1 中相等。

</div>

<div data-mb-solution="ch105-ex05-answer" data-mb-for="ch105-ex05">

**105.5 解。** 原来 $PH$ 的有限投射类为 $(0,1)$，所以练习 105.1 给 $d_0([(1,0)])=(0,1)$、$d_0([(0,1)])=(0,-1)$。第一分量评价 $\psi$ 在 K0 上将 $(a,b)$ 送到整数 $a$，两类因此均变为零。由命题 105.5，这正是两扩张表示的 $d_0$ 值。也可直接看原投影 $P$ 的有限角是 $(0,1)$，基础扩张后变成零投影，于是两份扩张表示都只读取参数的第二个复数分量，两份像完全相同，任何相对投影指数均为零。

</div>

## 第一百零六章

<div data-mb-solution="ch106-ex01-answer" data-mb-for="ch106-ex01">

**106.1 解。** 由实轴换元的差商论证，$\delta a_\varphi=-a_{\varphi'}$。由于 $\varphi'\in C_c^\infty$，可以将同样计算用于 $a_{\varphi'}$。递归得到 $\delta^k a_\varphi=(-1)^k a_{\varphi^{(k)}}=(-1)^k\int\varphi^{(k)}(s)\alpha_s(a)\,ds$，在每一步所得函数仍是紧支撑光滑函数，故相应定义域条件确实满足。

</div>

<div data-mb-solution="ch106-ex02-answer" data-mb-for="ch106-ex02">

**106.2 解。** 写 $R_\lambda=R_\lambda^+$。对 $a\in A$，$R_\mu a$ 在定义域内，且 $(\lambda-\delta)R_\mu a=a+(\lambda-\mu)R_\mu a$。左乘 $R_\lambda$ 用双侧逆得 $R_\mu a=R_\lambda a+(\lambda-\mu)R_\lambda R_\mu a$。移项即 $R_\lambda-R_\mu=(\mu-\lambda)R_\lambda R_\mu$。交换 $\lambda,\mu$ 再乘负号得到同一左端等于 $(\mu-\lambda)R_\mu R_\lambda$；$\lambda\ne\mu$ 时除系数即可，参数相同当然交换。

</div>

<div data-mb-solution="ch106-ex03-answer" data-mb-for="ch106-ex03">

**106.3 解。** $HE_{13}=-2E_{13}$、$E_{13}H=4E_{13}$，所以 $\delta E_{13}=-6iE_{13}$，$\alpha_t(E_{13})=e^{-6it}E_{13}$。积分 $\int_0^\infty e^{-(3+6i)t}\,dt=(3+6i)^{-1}$，故 $R_3^+(E_{13})=E_{13}/(3+6i)$。中心化矩阵 $H-I$ 的范数为三，给出 $\|\delta\|\le6$，而 $E_{13}$ 为范数一并达到六，故相等。

</div>

<div data-mb-solution="ch106-ex04-answer" data-mb-for="ch106-ex04">

**106.4 解。** 由于 $||\sin(\theta+t)|-|\sin\theta||\le|\sin(\theta+t)-\sin\theta|\le |t|$，轨道范数连续。但在 $\theta=0$，右差商趋于一，左差商趋于负一，因此生成元所要求的两侧范数极限不可能存在。取平滑卷积 $f_n\to f$ 虽可一致逼近，但如果 $\delta f_n$ 也一致收敛，生成元闭性就会给出 $f\in\mathcal D(\delta)$，矛盾。闭性只约束元素和变化率都收敛的情形。

</div>

<div data-mb-solution="ch106-ex05-answer" data-mb-for="ch106-ex05">

**106.5 解。** 定理 106.4 给出 $\lambda R_\lambda^+a\in\mathcal D(\delta)$。令 $s=\lambda t$，

$$
\|\lambda R_\lambda^+a-a\|\le\int_0^\infty e^{-s}\|\alpha_{s/\lambda}(a)-a\|\,ds\to0,
$$

由点范数连续性和支配函数 $2\|a\|e^{-s}$ 得极限。若某个 $\lambda R_\lambda^+a=a$，则 $a$ 已在定义域内，且 $(\lambda-\delta)a=\lambda a$，故 $\delta a=0$；积分公式推出固定。

</div>

## 第一百零七章

<div data-mb-solution="ch107-ex01-answer" data-mb-for="ch107-ex01">

**107.1 解。** $\alpha_z(E_{12})=e^{-2iz}E_{12}$，$\alpha_z(E_{21})=e^{2iz}E_{21}$，于是 $\alpha_{iy}(E_{12})=e^{2y}E_{12}$，$\alpha_{iy}(E_{21})=e^{-2y}E_{21}$。$\alpha_{iy}(E_{12}^*)=e^{-2y}E_{21}=\alpha_{-iy}(E_{12})^*$。原矩阵单位范数均为一；$y\ne0$ 时其中一个延拓范数大于一，另一个小于一，因此不等距，也不保持星。

</div>

<div data-mb-solution="ch107-ex02-answer" data-mb-for="ch107-ex02">

**107.2 解。** 双重积分的范数由 $\|a\|g_\eta(t)g_\varepsilon(s)$ 支配，积分有限；因此可先在有限矩形内用一致逼近及 Riemann 积分换序，再控制矩形外的尾部。流性质使被积观测量成为 $\alpha_{s+t}(a)$。卷积核为

$$
(g_\eta*g_\varepsilon)(r)=\frac1{\pi\eta\varepsilon}\int_{\mathbb R}
e^{-s^2/\varepsilon^2-(r-s)^2/\eta^2}\,ds
=\frac{e^{-r^2/(\varepsilon^2+\eta^2)}}{\sqrt{\pi(\varepsilon^2+\eta^2)}}.
$$

后式由配平方并用高斯积分得到。因此合成等于参数为 $\sqrt{\varepsilon^2+\eta^2}$ 的滤波。

</div>

<div data-mb-solution="ch107-ex03-answer" data-mb-for="ch107-ex03">

**107.3 解。** $\alpha_t(f_1)=e^{it}f_1$。令 $G(n)=\int_{\mathbb R}g_\varepsilon(s)e^{ins}\,ds$，由 $sg_\varepsilon(s)=-\varepsilon^2 g_\varepsilon'(s)/2$ 及分部积分，$G'(n)=-\varepsilon^2nG(n)/2$、$G(0)=1$，故 $G(n)=e^{-\varepsilon^2 n^2/4}$。取 $n=1$，得到 $(f_1)_\varepsilon=e^{-\varepsilon^2/4}f_1$，其生成元为 $ie^{-\varepsilon^2/4}f_1$ 并非零。该元素整解析且随 $\varepsilon\downarrow0$ 图范数收敛到 $f_1$，但从未成为固定点。

</div>

<div data-mb-solution="ch107-ex04-answer" data-mb-for="ch107-ex04">

**107.4 解。** $\rho$、$H$ 均为对角矩阵，故对易且态不变。$\rho$ 的三个特征值严格正，因此可用完整的 Hilbert–Schmidt 空间实现。若 $(h_1,h_2,h_3)=(0,1,3)$，则 $L(E_{ij})=(h_i-h_j)E_{ij}$，九个矩阵单位构成正交归一基。谱集合为 $\{-3,-2,-1,0,1,2,3\}$，零具有三个对角本征向量，其他六个本征值各一次。$\Omega=\operatorname{diag}(1,\sqrt2,\sqrt3)/\sqrt6$ 为对角矩阵，所以 $L\Omega=0$。

</div>

<div data-mb-solution="ch107-ex05-answer" data-mb-for="ch107-ex05">

**107.5 解。** 取 $\eta=(1,-1)^T/\sqrt2$，令 $a=\eta\eta^*$ 为秩一投影，则 $a\xi=0$，所以 $\|\pi(a)\Omega\|^2=\omega(a^*a)=0$。而 $e^{i\pi H}=\operatorname{diag}(1,-1)$ 恰好交换 $\xi,\eta$，故 $\alpha_\pi(a)=\xi\xi^*$，其态值和平方范数均为一。因此零向量会被公式送到非零向量，不能定义线性实现者。

</div>

## 第一百零八章

<div data-mb-solution="ch108-ex01-answer" data-mb-for="ch108-ex01">

**108.1 解。** $a$ 整解析且 $\alpha_{i\beta}(a)=e^{-\beta\lambda}a$。在 KMS 恒等式中取 $b=1$ 得 $(1-e^{-\beta\lambda})\omega(a)=0$，由于 $\beta\lambda$ 为非零实数，系数不零。零逆温时可取圆周平移，$a(e^{i\theta})=e^{i\theta}$ 是度一元；在 $1$ 处的点值态为迹所以为零逆温 KMS 态，却有 $\omega(a)=1$。

</div>

<div data-mb-solution="ch108-ex02-answer" data-mb-for="ch108-ex02">

**108.2 解。** $e^{-\beta H}=\operatorname{diag}(1,1/4)$，归一密度为 $\operatorname{diag}(4/5,1/5)$。$\alpha_z(E_{21})=e^{2iz}E_{21}$，所以 $a\alpha_z(b)=e^{2iz}E_{11}$，$F(z)=(4/5)e^{2iz}$。下边界即此实时间值；上边界 $F(t+i\beta)=(1/5)e^{2it}$，因 $\alpha_t(b)a=e^{2it}E_{22}$，恰等于交换次序后的期望。

</div>

<div data-mb-solution="ch108-ex03-answer" data-mb-for="ch108-ex03">

**108.3 解。** 三角多项式构成范数稠密且平移不变的解析星代数。对 $u^m=e^{im\theta}$，其中 $m$ 为整数，取 $m\ne0$ 得 $\omega(u^m)=0$ 由练习 108.1；且 $\omega(1)=1$。Haar 积分恰满足这些值，故由稠密性它是唯一候选。对 $u^m,u^n$，若 $m+n\ne0$ 两边都零；若 $m+n=0$，KMS 右端可能出现系数 $e^{-\beta m}$，所以 Haar 积分在 $m=-n\ne0$ 时左端为一、右端为 $e^{-\beta m}\ne1$。因此实际没有满足 KMS 的态。结论为 $\beta\ne0$ 无 KMS 态，Haar 只是唯一不变态。三角多项式的检验证出失败，而无需调用推广命题；若通过才可用命题 108.3 推广。

</div>

<div data-mb-solution="ch108-ex04-answer" data-mb-for="ch108-ex04">

**108.4 解。** 第一块归一 Gibbs 密度为 $\operatorname{diag}(3/4,1/4)$，第二块只有一个态。故全部 KMS 态为

$$
\omega_p(a,z)=p(3a_{11}+a_{22})/4+(1-p)z,\qquad 0\le p\le1.
$$

两块各自的态均忠实，直和态忠实当且仅当两块权均严格正，即 $0<p<1$；端点分别杀掉一个整个矩阵块。

</div>

<div data-mb-solution="ch108-ex05-answer" data-mb-for="ch108-ex05">

**108.5 解。** 密度为 $\operatorname{diag}(1,1,e^{-2\beta},e^{-5\beta})/(2+e^{-2\beta}+e^{-5\beta})$。正无穷极限为 $\operatorname{diag}(1/2,1/2,0,0)$，负无穷时除分子分母以 $e^{-5\beta}$ 得 $\operatorname{diag}(0,0,0,1)$。任何固定有限实逆温的 Gibbs 密度严格正，矩阵因子中又唯一，故这两个极限都不是固定有限温度的 KMS 态。若 $H$ 为标量，所有温度的 Gibbs 态相同，才不存在这种由极端温度导致的失秩。

</div>

## 第一百零九章

<div data-mb-solution="ch109-ex01-answer" data-mb-for="ch109-ex01">

**109.1 解。** 流恒等，任意 $\beta$ 的 KMS 公式均退化为迹条件，给定态满足。$\omega((a,b)^*(a,b))=\operatorname{Tr}(a^*a)/2$，其零点恰当 $a=0$。因此 $N_\omega=0\oplus M_3(\mathbb C)$，GNS 忠实商为 $M_2(\mathbb C)$ 并带归一迹。

</div>

<div data-mb-solution="ch109-ex02-answer" data-mb-for="ch109-ex02">

**109.2 解。** $\rho=\operatorname{diag}(2/3,1/3)$，且 $\Lambda(a)$ 对应 $X=a\rho^{1/2}$。右乘 $b$ 的像是 $ab\rho^{1/2}=X\rho^{-1/2}b\rho^{1/2}$。对 $b=E_{21}$，$\rho^{-1/2}b\rho^{1/2}=\sqrt2 E_{21}$，故 $R_b(X)=\sqrt2 XE_{21}$。HS 范数中右乘 $E_{21}$ 的算子范数为一（例如 $E_{12}E_{21}=E_{11}$ 达到），所以 $\|R_b\|=\sqrt2$。另一方面，$\alpha_{-i\beta/2}(E_{21})=e^{\beta/2}E_{21}=\sqrt2 E_{21}$，正好达到定理的界。

</div>

<div data-mb-solution="ch109-ex03-answer" data-mb-for="ch109-ex03">

**109.3 解。** $L(X)=HX-XH$，故对 $(E_{11},E_{12},E_{21},E_{22})$ 的相应本征值为 $(0,-1,1,0)$；$\Delta=e^{-\beta L}$ 的相应本征值为 $(1,2,1/2,1)$。$J$ 作用将 $X=a\rho^{1/2}$ 送到 $\alpha_{i\beta/2}(a^*)\rho^{1/2}=e^{-\beta H/2}a^*e^{\beta H/2}\rho^{1/2}$。因为 $\rho^{1/2}=Z^{-1/2}e^{-\beta H/2}$，该式等于 $\rho^{1/2}a^*=X^*$，所以 $J$ 是 HS 空间上的共轭转置。

</div>

<div data-mb-solution="ch109-ex04-answer" data-mb-for="ch109-ex04">

**109.4 解。** $T e_n=e^{-\beta n/2}e_n$，所以定义域为 $\{\xi=(\xi_n)\in\ell^2:\sum_{n\in\mathbb Z}e^{-\beta n}|\xi_n|^2<\infty\}$。当 $n\to-\infty$，本征值无界，故并非整个空间。$G_\varepsilon$ 的系数为 $e^{-\varepsilon^2n^2/4}\le1$，而 $TG_\varepsilon$ 的系数为

$$
e^{-\beta n/2-\varepsilon^2n^2/4}
=e^{\beta^2/(4\varepsilon^2)}e^{-\varepsilon^2(n+\beta/\varepsilon^2)^2/4},
$$

一致不超过 $e^{\beta^2/(4\varepsilon^2)}$，所以也有界。这个结论只用谱计算，不表示任意 $L$ 都能作为热平衡的 GNS 生成元。

</div>

<div data-mb-solution="ch109-ex05-answer" data-mb-for="ch109-ex05">

**109.5 解。** 对稠密向量 $\Lambda(a)$，$R_bR_c\Lambda(a)=R_b\Lambda(ac)=\Lambda(acb)=R_{cb}\Lambda(a)$。再用定理 109.3，记 $d=\alpha_{-i\beta/2}(b)$，则 $R_b^*=J\pi(d)J$。取 $c=\alpha_{i\beta}(b^*)$，注意星运算使复参数共轭，于是 $\alpha_{-i\beta/2}(c)^*=\alpha_{i\beta/2}(c^*)=\alpha_{-i\beta/2}(b)=d$，故 $R_b^*=R_{\alpha_{i\beta}(b^*)}$。乘法次序反转且伴随经虚时间扭转，所以它不是原代数的普通星表示。

</div>

## 第一百一十章

<div data-mb-solution="ch110-ex01-answer" data-mb-for="ch110-ex01">

**110.1 解。** 在第二变量线性的内积约定下，对任意 $\xi,\eta$，
$$
\langle\eta,x_k\xi\rangle=\int k(s)\langle\eta,\gamma_s(x)\xi\rangle\,ds
=\left\langle\int \bar k(s)\gamma_s(x^*)\eta\,ds,\xi\right\rangle.
$$
故 $(x_k)^*=(x^*)_{\bar k}$。若 $k\ge0$ 且积分为一，单位始终固定；对任意矩阵级 $[x_{ij}]\ge0$ 和向量组 $(\xi_i)$，$\sum_{ij}\langle\xi_i,\gamma_s(x_{ij})\xi_j\rangle\ge0$，乘非负权再积分仍非负，故完全正。

</div>

<div data-mb-solution="ch110-ex02-answer" data-mb-for="ch110-ex02">

**110.2 解。** 若 $C=0$ 则全为零。否则给 $\eta>0$，紧集 $K$ 由有限个半径 $\eta/(2C)$ 球覆盖，选球中心 $\xi_1,\ldots,\xi_m$。对各中心强收敛，可取一个共同的网指标，使往后每个 $\|T_j\xi_i\|<\eta/2$。任取 $\xi\in K$，选适当中心，便有 $\|T_j\xi\|\le\|T_j\xi_i\|+C\|\xi-\xi_i\|<\eta$。缺乏一致有界性时，固定有限覆盖不能统一控制球内误差。

</div>

<div data-mb-solution="ch110-ex03-answer" data-mb-for="ch110-ex03">

**110.3 解。** $e^{-\beta H}=\operatorname{diag}(1,1,1/2)$，归一密度 $\rho=\operatorname{diag}(2/5,2/5,1/5)$。由定理 110.4，中心化子为 $\{x:[x,H]=0\}=M_2(\mathbb C)\oplus\mathbb C$（前两坐标构成完整矩阵块，与第三坐标的交叉元为零）。两块的态总权为 $4/5$ 与 $1/5$，第一块上的态是 $(2/5)\operatorname{Tr}$。$E_{12},E_{21}$ 均属该代数，但其乘积为 $E_{11}$ 和 $E_{22}$，不相等。

</div>

<div data-mb-solution="ch110-ex04-answer" data-mb-for="ch110-ex04">

**110.4 解。** 密度 $\rho=\operatorname{diag}(3/4,1/4)$。取 $a=E_{12},b=E_{21}$，则 $\phi(ab)=3/4$、$\phi(ba)=1/4$。中心化子为对角矩阵代数（两个能级不同），其中乘法本来交换，因此态限制必为迹。它是加权的对角迹，两个权无须相等。

</div>

<div data-mb-solution="ch110-ex05-answer" data-mb-for="ch110-ex05">

**110.5 解。** Haar 积分对非零非负连续函数严格为正（由该函数在某邻域正并且 Haar 测度赋予非空开集正测度），故忠实。平移不改变 Haar 积分，且交换代数的任何态为迹，所以在零逆温满足 KMS。它的中心化子是全 $C(\mathbb T)$；平移固定函数只是常数。定理 110.4 如果要求 $F(z+i\beta)=F(z)$，在 $\beta=0$ 时只得到恒等的零周期，不能从虚方向的单个紧区间覆盖全平面，Liouville 论证失效。同样的反例在其 GNS 弱闭包 $L^\infty(\mathbb T)$ 中成立，固定函数几乎处处为常数（可从各非零 Fourier 系数为零得到）。

</div>

## 第一百一十一章

<div data-mb-solution="ch111-ex01-answer" data-mb-for="ch111-ex01">

**111.1 解。** 负时间平均的谱乘子对 $\lambda\ne0$ 为 $(1-e^{-iT\lambda})/(iT\lambda)=\overline{m_T(\lambda)}$，零处为一。其模不超过一且在非零频率处趋零，故同样向量范数趋向 $P_0\xi$。在 $\Omega$ 上，平均算子趋 $P_0x\Omega$；在 $M'\Omega$ 上及再由一致范数界推广到所有向量，得到强及伴随强收敛。两种极限在 $\Omega$ 上相同且都在 $M$ 中，由分离性它们相等，即仍为 $E(x)$。

</div>

<div data-mb-solution="ch111-ex02-answer" data-mb-for="ch111-ex02">

**111.2 解。** 谱投影分别为 $P_0=E_{11}+E_{33}$ 和 $P_3=E_{22}$，此处 $P_0$ 是 $H$ 的零能级投影而不是 Hilbert 空间平均投影。$E(x)$ 保留 $x_{11},x_{13},x_{31},x_{33},x_{22}$，其他元素置零。固定代数是坐标 $\{1,3\}$ 上的 $M_2(\mathbb C)$ 和坐标 $\{2\}$ 上的 $\mathbb C$。密度 $\rho=Z^{-1}\operatorname{diag}(1,e^{-3\beta},1)$ 与两个投影对易，$\sum_\lambda P_\lambda\rho P_\lambda=\rho$，故 $\operatorname{Tr}(\rho E(x))=\operatorname{Tr}(\rho x)$。

</div>

<div data-mb-solution="ch111-ex03-answer" data-mb-for="ch111-ex03">

**111.3 解。** 令 $F(x)=T_0^{-1}\int_0^{T_0}\gamma_t(x)\,dt$。由于周期性，实轴上平移一个完整周期积分不变，故 $\gamma_s(F(x))=F(x)$。写 $T=nT_0+r$，$0\le r<T_0$。于是
$$
E_T(x)-F(x)=-\frac rT F(x)+\frac1T\int_0^r\gamma_t(x)\,dt.
$$
范数不超过 $2r\|x\|/T<2T_0\|x\|/T$，所以 $E_T(x)$ 甚至范数收敛到 $F(x)$。而已知强星极限为 $E(x)$，由唯一性两者相等。

</div>

<div data-mb-solution="ch111-ex04-answer" data-mb-for="ch111-ex04">

**111.4 解。** $E(x)\Omega=P_0 x\Omega$，因此 $\|E(x)\|_{\phi,2}=\|P_0x\Omega\|\le\|x\Omega\|=\|x\|_{\phi,2}$。同时 $(x-E(x))\Omega=(1-P_0)x\Omega$。因正交投影的两部分互相正交，
$$
\|x\|_{\phi,2}^2=\|E(x)\|_{\phi,2}^2+\|x-E(x)\|_{\phi,2}^2.
$$
这是保态期望的正交性，并不声称其为算子范数下的最小距离投影。

</div>

<div data-mb-solution="ch111-ex05-answer" data-mb-for="ch111-ex05">

**111.5 解。** 第 $n$ 块平均为 $m_T(-1/n)E_{12}$，对每个固定 $n$ 趋零且模不超过一。对向量 $\xi=(\xi_n)\in\mathcal K$，$\|E_T(x)\xi\|^2=\sum_n |m_T(-1/n)|^2\|E_{12}\xi_n\|^2\to0$，用可求和的 $\|\xi_n\|^2$ 支配。固定有限 $T$ 后让 $n\to\infty$，$m_T(-1/n)\to1$，故算子范数为一。若只剩前 $N_0$ 块，$|m_T(-1/n)|\le\min(1,2n/T)$，所以范数不超过 $\min(1,2N_0/T)$，给出 $O(T^{-1})$ 的收敛速率。无限块中此界无法统一趋零。

</div>

## 第一百一十二章

<div data-mb-solution="ch112-ex01-answer" data-mb-for="ch112-ex01">

**112.1 解。** 令 $X_j=E_{j1}\in M_3$，$X=\sum_{j=1}^3 X_j\otimes E_{1j}$。行范数平方为 $\|\sum_jX_jX_j^*\|=\|I_3\|=1$。其像的列范数平方为 $\|\sum_jX_j^*X_j\|=\|3E_{11}\|=3$。因此比例 $\sqrt3$，在标量层 $X_j$ 均为复标量，$\sum X_jX_j^*=\sum X_j^*X_j=\sum|X_j|^2$，故没有差异。

</div>

<div data-mb-solution="ch112-ex02-answer" data-mb-for="ch112-ex02">

**112.2 解。** 若 $\eta\in\ker Q$，取向量 $(s\xi,\eta)$，其中 $s\in\mathbb C$。正性意味着 $|s|^2\langle\xi,P\xi\rangle+2\operatorname{Re}(\bar s\langle\xi,X\eta\rangle)\ge0$ 对所有 $s$ 成立。若 $\langle\xi,X\eta\rangle\ne0$，可让 $s$ 沿使线性项为负的方向且模足够小，线性负项压倒二次项，矛盾。因此对任意 $\xi$ 都有内积为零，$X\eta=0$。交换两块并以 $X^*$ 代替 $X$，证 $X^*|_{\ker P}=0$。

</div>

<div data-mb-solution="ch112-ex03-answer" data-mb-for="ch112-ex03">

**112.3 解。** 对 $X=[x_{ij}]\in M_n(E)$，任取 $\mathbb C^n$ 的单位列向量 $\xi,\eta$，有
$$
|\xi^* f^{(n)}(X)\eta|=|f(\xi^*X\eta)|\le\|f\|\|\xi^*X\eta\|\le\|f\|\|X\|.
$$
最后一步是标量矩阵夹乘范数关系；$\xi^*X\eta$ 属于 $E$ 的线性组合。取两个单位列的上确界得 $\|f^{(n)}(X)\|\le\|f\|\|X\|$，于是 $\|f\|_{\rm cb}\le\|f\|$，而一级已经给反向不等式。

</div>

<div data-mb-solution="ch112-ex04-answer" data-mb-for="ch112-ex04">

**112.4 解。** 令 $s=\begin{pmatrix}0&E_{12}\\0&0\end{pmatrix}$，则 $s,s^*\in\mathcal S(E)$，但 $ss^*=\operatorname{diag}(E_{11},0)$，第一对角块不是 $I_2$ 的标量倍数，故 $ss^*\notin\mathcal S(E)$。$|z|\le1$ 当且仅当 $u$ 普通收缩（$E_{12}$ 范数一）；由练习 112.3 对标量泛函而言也等价于完全收缩。定理 112.4 即给 $\Psi_u$ 的完全正性刻画。

</div>

<div data-mb-solution="ch112-ex05-answer" data-mb-for="ch112-ex05">

**112.5 解。** 单级的 $u$ 等距，给任意 $\mathcal S(R_d)$ 的正块使用定理 112.4 反向证明的 $n=1$ 情形，得 $\Psi_u$ 在单级保正。令 $X=\sum_{j=1}^d E_{j1}\otimes E_{1j}\in M_d(R_d)$，由命题 112.2 $\|X\|=1$，而 $\|u^{(d)}(X)\|=\sqrt d>1$。因此重排后的 $M_d(\mathcal S(R_d))$ 元素 $\begin{pmatrix}I&X\\X^*&I\end{pmatrix}$ 是正元，逐块映射后因右上块范数超过一而不正。故 $\Psi_u$ 不是完全正。

</div>

## 第一百一十三章

<div data-mb-solution="ch113-ex01-answer" data-mb-for="ch113-ex01">

**113.1 解。** 取 $K$ 为有限个原 Hilbert 空间副本的直和，$\sigma(a)=\operatorname{diag}(a,\ldots,a)$，$V\xi=(A_i^*\xi)_i$、$W\xi=(B_i\xi)_i$。则 $V^*\sigma(a)W=\sum_i A_i a B_i$，且 $V^*V=\sum_i A_i A_i^*$、$W^*W=\sum_i B_i^*B_i$。由表示夹乘上界，
$$
\|u\|_{\rm cb}\le\|V\|\|W\|=\|\sum_i A_i A_i^*\|^{1/2}\|\sum_i B_i^*B_i\|^{1/2}.
$$
不要求任一 $B_i$ 等于 $A_i^*$。

</div>

<div data-mb-solution="ch113-ex02-answer" data-mb-for="ch113-ex02">

**113.2 解。** 取 $\sigma$ 为 $M_2$ 的标准表示，$V:\mathbb C\to\mathbb C^2$ 为 $V(1)=e_1$、$W(1)=e_2$，则 $\widetilde u(a)=\langle e_1,ae_2\rangle=a_{12}$。它延拓给定的 $u$，且表示夹乘范数上界为一，$E_{12}$ 取到一。令正元 $p=\frac12\begin{pmatrix}1&i\\-i&1\end{pmatrix}$（为秩一投影），则 $\widetilde u(p)=i/2$ 不是非负实数，故该延拓不是正映射。

</div>

<div data-mb-solution="ch113-ex03-answer" data-mb-for="ch113-ex03">

**113.3 解。** 取投影 $P=(I+D)/2=E_{11}$、$Q=(I-D)/2=E_{22}$。直接展开有 $PaP-QaQ=(Da+aD)/2=u(a)$，令 $u_+(a)=PaP$、$u_-(a)=QaQ$，两者完全正。其和是含幺对角压缩，范数为一。也可由 $\|u^{(n)}(X)\|\le(\|D\|\|X\|+\|X\|\|D\|)/2=\|X\|$ 给完全有界范数上界，取 $a=E_{11}$ 达到一，故 $\|u\|_{\rm cb}=1=\|u_++u_-\|$。$u(E_{22})=-E_{22}$，说明它并非正映射。

</div>

<div data-mb-solution="ch113-ex04-answer" data-mb-for="ch113-ex04">

**113.4 解。** 可取 $\widetilde u_1(a,b,c)=(a,a,c)$、$\widetilde u_2(a,b,c)=(b,b,c)$。它们都是含幺星同态（逐坐标运算），故完全正且完全收缩，值域皆为 $E$，在 $(a,a,c)$ 上均为恒等。但对 $(1,0,0)$，前者取 $(1,1,0)$，后者取 $(0,0,0)$，所以延拓不唯一。本例并没有给出对一般非交换值域的延拓定理。

</div>

<div data-mb-solution="ch113-ex05-answer" data-mb-for="ch113-ex05">

**113.5 解。** 在基 $(e_1\otimes e_1,e_1\otimes e_2,e_2\otimes e_1,e_2\otimes e_2)$ 上，
$$
F=\begin{pmatrix}1&0&0&0\\0&0&1&0\\0&1&0&0\\0&0&0&1\end{pmatrix}.
$$
取单位向量 $(e_1\otimes e_2-e_2\otimes e_1)/\sqrt2$，则 $F$ 将其送到负自身，所以 $F$ 不正。设 $\zeta=e_1\otimes e_1+e_2\otimes e_2$，正元 $|\zeta\rangle\langle\zeta|=\sum_{i,j}E_{ij}\otimes E_{ij}$ 经 $\tau^{(2)}$ 恰为 $F$，故不保正。而 $F$ 范数为一、$\tau^{(2)}(F)$ 的范数为二，故 $\|\tau^{(2)}\|\ge2$；命题 113.4 给上界二，所以等号。

</div>

## 第一百一十四章

<div data-mb-solution="ch114-ex01-answer" data-mb-for="ch114-ex01">

**114.1 解。** 完全正使 $m$ 为正，可写 $m_{ij}=\langle v_i,v_j\rangle$。$m_{ii}=\|v_i\|^2=0$ 推出 $v_i=0$，所以所有 $m_{ij}$ 和 $m_{ji}$ 均为零。一般符号无此约束：例如 $m=E_{12}$ 对角全零，但非对角 $(1,2)$ 元为一；其乘子保留一个非对角坐标，且不保正。

</div>

<div data-mb-solution="ch114-ex02-answer" data-mb-for="ch114-ex02">

**114.2 解。** 两个特征值为 $1\pm|z|$，因此正性恰当 $|z|\le1$，而对角为一。可在 $\mathbb C^2$ 中取 $v_1=(1,0)^T$、$v_2=(z,\sqrt{1-|z|^2})^T$，则 $\langle v_1,v_2\rangle=z$，两向量范数均为一，Gram 矩阵就是 $m$。由定理 114.1 得结论。

</div>

<div data-mb-solution="ch114-ex03-answer" data-mb-for="ch114-ex03">

**114.3 解。** 令 $D_p=\operatorname{diag}(p_i)$、$D_q=\operatorname{diag}(q_j)$，则 $S_m(a)=D_p^*aD_q$，范数不超过 $\max_i|p_i|\max_j|q_j|$，而取使乘积最大的一对矩阵单位 $E_{ij}$ 达到上界。取 $d=2$、$p=(1,1)$、$q=(1,-1)$，则范数一，映射 $a\mapsto a\operatorname{diag}(1,-1)$ 把正单位送到含负特征值的算子，故不保正。

</div>

<div data-mb-solution="ch114-ex04-answer" data-mb-for="ch114-ex04">

**114.4 解。** 该符号是 $d=2$ 的 Fourier 矩阵，故命题 114.4 给范数 $\sqrt2$。具体取输入 $a=m/\sqrt2$，因 $mm^*=2I$，其范数为一，而 $S_m(a)=\mathbf1\mathbf1^*/\sqrt2$ 范数为 $\sqrt2$。符号 $m$ 的第二对角元为负，故不正，乘子也不保正（例如 $S_m(E_{22})=-E_{22}$）。

</div>

<div data-mb-solution="ch114-ex05-answer" data-mb-for="ch114-ex05">

**114.5 解。** 取 $\widetilde\xi_i=\xi_i\otimes u_i$、$\widetilde\eta_j=\eta_j\otimes v_j$，由 Hilbert 张量积内积，
$$
\langle\widetilde\xi_i,\widetilde\eta_j\rangle=\langle\xi_i,\eta_j\rangle\langle u_i,v_j\rangle=m_{ij}n_{ij}.
$$
各范数为相应分量范数乘积，故两族上界乘积不超过两个原因子的上界乘积。分别选择定理 114.3 的最优因子，得到 $\|S_{m\circ n}\|\le\|S_m\|\|S_n\|$。这也和两个乘子的复合范数界一致。

</div>

## 第一百一十五章

<div data-mb-solution="ch115-ex01-answer" data-mb-for="ch115-ex01">

**115.1 解。** 若 $\xi\in\ell^2(I)$，对于每个整数 $n\ge1$，集合 $F_n=\{i:|\xi_i|\ge1/n\}$ 必为有限，否则平方和无有限上界。非零坐标集合包含于 $\bigcup_nF_n$，至多可数。又平方和有限，截取有限个坐标可使尾部平方和任意小，给稠密性。因此只需在有限支撑向量上定义矩阵系数半双线性型，一致范数界就使其唯一延拓到全空间。

</div>

<div data-mb-solution="ch115-ex02-answer" data-mb-for="ch115-ex02">

**115.2 解。** 令 $v_i=\sqrt{1-r^2}\sum_{k\ge0}r^k e_{i-k}$。级数在 $\ell^2$ 收敛，且 $\|v_i\|^2=(1-r^2)\sum_{k\ge0}r^{2k}=1$（$r=0$ 时仅首项）。若 $i\ge j$，重合坐标满足 $i-k=j-l$，即 $k=l+i-j$，于是
$$
\langle v_i,v_j\rangle=(1-r^2)\sum_{l\ge0} r^{l+i-j}r^l=r^{i-j}.
$$
若 $i<j$，由取共轭的对称性仍为 $r^{|i-j|}$，因 $r$ 实数。于是符号是对角为一的正 Gram 核，命题 115.4 给正规含幺完全正。

</div>

<div data-mb-solution="ch115-ex03-answer" data-mb-for="ch115-ex03">

**115.3 解。** 取 $v_i=e_i\in\ell^2(I)$ 为单位向量，$\langle v_i,v_j\rangle=\delta_{ij}$，故是正核且对角为一，由命题 115.4 得正规含幺完全正。输出算子仅有对角系数 $\langle e_i,ae_i\rangle$，这些系数有界于 $\|a\|$；其值域是全部有界对角算子，即自然表示的 $\ell^\infty(I)$，因为每个对角算子被截取映射固定。

</div>

<div data-mb-solution="ch115-ex04-answer" data-mb-for="ch115-ex04">

**115.4 解。** 定义有界对角算子 $D_p,D_q$ 后，$S_m(a)=D_p^*aD_q$，其范数上界为 $\|p\|_\infty\|q\|_\infty$。取任意 $\varepsilon>0$，用坐标 $i,j$ 使 $|p_i|>\|p\|_\infty-\varepsilon$、$|q_j|>\|q\|_\infty-\varepsilon$（若相应上确界为零则乘子本身零）。输入范数一的秩一单位 $E_{ij}$，输出范数 $|p_iq_j|$，让 $\varepsilon\downarrow0$ 给反向不等式。故范数正是两上确界乘积，即使没有最大值。

</div>

<div data-mb-solution="ch115-ex05-answer" data-mb-for="ch115-ex05">

**115.5 解。** 对 $n\ge2$，利用 $1/t$ 递减，$\sum_{k=1}^{n-1}1/k\ge\int_1^n dt/t=\log n$，且 $(n-1)/n\le1$，所以给定下界成立；$n=1$ 时右侧为负也成立。闭下三角符号等于严格下三角符号加 $\delta_{ij}$，对角乘子范数一。若闭下三角乘子有界，则减去对角截取会给出有界严格下三角乘子，与命题 115.5 矛盾。故闭下三角也不定义全 $B(\ell^2(\mathbb N))$ 上的有界 Schur 乘子。

</div>

## 第一百一十六章

<div data-mb-solution="ch116-ex01-answer" data-mb-for="ch116-ex01">

**116.1 解。** $\|a\|=2,\|b\|=1$，由纯张量公式 $\|a\otimes b\|_h=2$。取 $f(x)=\langle e_1,xe_1\rangle$、$g(x)=\langle e_1,xe_2\rangle$，两者范数均为一，且 $f(a)g(b)=2$，给匹配下界。乘法输出 $ab=2E_{12}$ 范数为二，也达到 Haagerup 上界。

</div>

<div data-mb-solution="ch116-ex02-answer" data-mb-for="ch116-ex02">

**116.2 解。** 设 $P:\mathbb C^p\to\mathbb C^{p+q}$、$Q:\mathbb C^q\to\mathbb C^{p+q}$ 为相应坐标等距嵌入，角矩阵写为 $\widetilde X=PXQ^*$。由矩阵标量夹乘不等式，$\|\widetilde X\|_h\le\|X\|_h$。又 $P^*\widetilde XQ=X$，再次应用得 $\|X\|_h\le\|\widetilde X\|_h$。故等距。矩形放大可视为一个方阵放大的角，完全有界范数的统一上界仍有效。

</div>

<div data-mb-solution="ch116-ex03-answer" data-mb-for="ch116-ex03">

**116.3 解。** 行因子 $[E_{11},E_{21},\ldots,E_{d1}]$ 的范数平方等于 $\|\sum_i E_{i1}E_{1i}\|=\|I_d\|=1$；列因子 $[E_{11},E_{12},\ldots,E_{1d}]^T$ 的范数平方也为 $\|\sum_i E_{i1}E_{1i}\|=1$。因此 $\|x\|_h\le1$。乘法输出 $\mu(x)=\sum_i E_{i1}E_{1i}=I_d$，范数一，而 $\mu$ 完全收缩，故 $\|x\|_h\ge1$。结论为一。

</div>

<div data-mb-solution="ch116-ex04-answer" data-mb-for="ch116-ex04">

**116.4 解。** 映射 $\lambda\otimes a\mapsto\lambda a$ 在代数上是同构。若 $X=A\odot_m B$，$A$ 为标量矩阵、$B$ 为 $E$ 矩阵，则其像为通常的 $AB$，范数不超过 $\|A\|\|B\|$，故完全收缩。反向对任意 $E$ 的矩阵 $Y=[y_{ij}]$，$[1\otimes y_{ij}]=I_p\odot_m Y$，范数不超过 $\|Y\|$。所以各矩阵层两映射均收缩且互逆，完成后为完全等距同构。

</div>

<div data-mb-solution="ch116-ex05-answer" data-mb-for="ch116-ex05">

**116.5 解。** 由标量行列夹乘，$\|X_{ij}\|_h\le\|X\|_h$；反向，利用单条目矩阵 $\iota_i X_{ij}\iota_j^*$ 的范数等于 $\|X_{ij}\|_h$（角嵌入），三角不等式给 $\|X\|_h\le\sum_{ij}\|X_{ij}\|_h$。两界作用于差值，给出矩阵范数收敛等价于每个条目收敛。有限个条目都可在完成空间逐个逼近，故矩阵完成恰为逐条目完成。用最大条目作为上界时本证明给常数 $pq$，不独立于尺寸；实际上标量全一 $p\times q$ 矩阵范数为 $\sqrt{pq}$、最大条目为一，已排除统一常数。

</div>

## 第一百一十七章

<div data-mb-solution="ch117-ex01-answer" data-mb-for="ch117-ex01">

**117.1 解。** 取三因子尺寸 $r=s=1$ 得上界 $\|a\|\|b\|\|c\|$。由代数结合性，$N_3(a\otimes b\otimes c)=\|(a\otimes b)\otimes c\|_h$。先将 $E\odot F$ 赋予 Haagerup 矩阵范数，并在其完成中使用纯张量公式，则右端为 $\|a\otimes b\|_h\|c\|=\|a\|\|b\|\|c\|$。由密子空间引理，完成前的同一范数也没有改变，故等号成立。

</div>

<div data-mb-solution="ch117-ex02-answer" data-mb-for="ch117-ex02">

**117.2 解。** $x^*x=\begin{pmatrix}1&2\\2&4\end{pmatrix}$，特征值为五和零，故奇异值为 $\sqrt5,0$。算子范数是最大奇异值 $\sqrt5$，迹范数是奇异值总和 $\sqrt5$。由定理 117.4 与 117.5，两张量范数相同；原因是矩阵秩一，只有一个非零奇异值。

</div>

<div data-mb-solution="ch117-ex03-answer" data-mb-for="ch117-ex03">

**117.3 解。** 奇异值为 $3,1,0$，故列乘行范数为三，而行乘列范数为四。取 $A=B=\operatorname{diag}(\sqrt3,1,0)$，$AB=x$ 且 $\|A\|_2=\|B\|_2=2$，这正是行乘列的最优因子，乘积为四。

</div>

<div data-mb-solution="ch117-ex04-answer" data-mb-for="ch117-ex04">

**117.4 解。** 交换因子使矩阵 $x$ 转置为 $x^{\mathsf T}$，二者有相同非零奇异值（由 SVD 转置即可）。因此范数比例为 $\|x\|_1/\|x\|\le\operatorname{rank}(x)\le\min(d,e)$。取矩形矩阵 $x$ 的前 $\min(d,e)$ 个对角元为一，其他为零，所有非零奇异值均为一，达到比例 $\min(d,e)$。逆映射的比例是 $\|x\|/\|x\|_1\le1$，秩一矩阵达到一，故逆映射标量层范数为一。这些是标量层结论，不自动提供逆映射完全有界范数的精确值。

</div>

<div data-mb-solution="ch117-ex05-answer" data-mb-for="ch117-ex05">

**117.5 解。** 前者输出 $\sum_i E_{i1}E_{1i}=\sum_i E_{ii}=I_d$，范数一；它为列乘行张量，对应矩阵 $I_d$ 的 Haagerup 范数一。后者输出 $\sum_i E_{1i}E_{i1}=dE_{11}$，范数 $d$；它为行乘列张量，对应 $I_d$ 的 Haagerup 范数 $d$。两者都恰达到乘法完全收缩的范数上界。不同是普通矩阵乘法不交换，交换工具中的两个张量因子同时改变了实际乘法次序。

</div>

## 第一百一十八章

<div data-mb-solution="ch118-ex01-answer" data-mb-for="ch118-ex01">

**118.1 解。** 含幺给 $\|u\|_{\rm cb}\ge1$，完全收缩故等于一。定理 118.2 给正可逆 $S$，$\|S\|\|S^{-1}\|=1$。正可逆算子的最大、最小谱值分别为 $\|S\|$ 与 $\|S^{-1}\|^{-1}$，所以它们相等，$S=\lambda I$，$\lambda>0$。于是相似不改变表示，$u(a)=\pi(a)$ 即为含幺星表示。

</div>

<div data-mb-solution="ch118-ex02-answer" data-mb-for="ch118-ex02">

**118.2 解。** $QW=I$，对 $P_1$ 为 $\ker Q$ 的正交补投影，有 $Q(1-P_1)=0$ 故 $Q(P_1W)=I$；$P_1W$ 的像在 $K_1$，而 $Q_1$ 单射，因此是其逆。若 $WH$ 含有 $\ker Q$ 的部分，$W$ 自身不映到 $K_1$，不能作为 $Q_1^{-1}$。交织等式 $Q\sigma(a)=u(a)Q$ 使核对 $\sigma(a)$ 不变，而 $a^*$ 也遍历代数，核对全部伴随不变，故约化。若 $u$ 不保乘法，则 $Q\sigma(a)\sigma(b)W\xi=u(ab)\xi$ 未必等于 $u(a)u(b)\xi$，连交织等式都无法推出。

</div>

<div data-mb-solution="ch118-ex03-answer" data-mb-for="ch118-ex03">

**118.3 解。** 由 $S$ 自伴正可逆，$u(a)^*=S^{-1}\pi(a^*)S$，故
$$
u(a)^*G=S^{-1}\pi(a^*)S^{-1}=Gu(a^*).
$$
反向设正可逆 $G$ 满足等式，取 $S=G^{-1/2}$，定义 $\pi(a)=G^{1/2}u(a)G^{-1/2}$。该映射含幺保乘法，且
$$
\pi(a)^*=G^{-1/2}u(a)^*G^{1/2}
=G^{1/2}u(a^*)G^{-1/2}=\pi(a^*).
$$
所以 $\pi$ 为星表示，且 $u=S\pi S^{-1}$。

</div>

<div data-mb-solution="ch118-ex04-answer" data-mb-for="ch118-ex04">

**118.4 解。** $P$ 的非零行是 $(1,3/4)$，其范数 $\sqrt{1+9/16}=5/4$。命题 118.4 的公式给 $\|2P-I\|=\sqrt{1+9/16}+3/4=2$，同样 $\|u\|_{\rm cb}=2$，定理 118.2 说明最优相似条件数为二。只取范数一的输入 $(1,0)$、输出 $P$ 得下界 $5/4$；用另一个范数一输入 $(1,-1)$ 得更强的二，故前者未捕获整个同态范数。

</div>

<div data-mb-solution="ch118-ex05-answer" data-mb-for="ch118-ex05">

**118.5 解。** 若 $\xi\in\ker P$，则 $Pu(a)\xi=u(a)P\xi=0$，所以 $\ker P$ 不变，且有界投影的核为闭空间。由构造 $P=SP_0S^{-1}$，$\ker P=S(\ker P_0)$，$\operatorname{ran}P=S(\operatorname{ran}P_0)$；在相似变换之前这两者是正交且约化的空间。原内积的正交补未必不变：命题 118.4 的非正交 $P$，$M=\mathbb C e_1$ 不变，但 $t\ne0$ 时 $P e_2=t e_1$，故 $M^\perp=\mathbb C e_2$ 不变性失败，而 $\ker P$ 给另外一个不变补空间。

</div>

## 第一百一十九章

<div data-mb-solution="ch119-ex01-answer" data-mb-for="ch119-ex01">

**119.1 解。** 比较 $u_d(ab)$ 的右上块 $d(ab)$ 与 $u_d(a)u_d(b)$ 的右上块 $\pi(a)d(b)+d(a)\pi(b)$，直接得 Leibniz 关系。若 $u_d$ 还保星，则 $u_d(a^*)$ 为上三角，而 $u_d(a)^*$ 为下三角（左下块 $d(a)^*$），相等迫使 $d(a)^*=0$ 对所有 $a$ 成立，因此 $d=0$。所以非零星导子并不会令这种上三角同态成为星表示。

</div>

<div data-mb-solution="ch119-ex02-answer" data-mb-for="ch119-ex02">

**119.2 解。** 直接矩阵相乘得 $P^2=P$；$P(\eta,\xi)=(\eta+T\xi,0)$，零条件等价于 $\eta=-T\xi$。交换方程右上角比较为 $d(a)+T\pi(a)=\pi(a)T$，其余三块自动相同，故恰当 $d(a)=\pi(a)T-T\pi(a)$ 成立。核作为这样的图空间是闭的。

</div>

<div data-mb-solution="ch119-ex03-answer" data-mb-for="ch119-ex03">

**119.3 解。** 最大与最小能级差为四，故对 $E_{13}$，$d(E_{13})=-4iE_{13}$ 取得普通范数下界四。用 $L=H-2I=\operatorname{diag}(-2,-1,2)$ 得同一导子，范数二，命题 119.1 给完全有界范数上界四，故相等。任意其他自伴实现 $L'$ 与 $H$ 之差和整个 $M_3$ 对易，故是实标量矩阵；$\max(|c|,|1+c|,|4+c|)\ge2$，且 $c=-2$ 达到。因此最小实现者范数二。

</div>

<div data-mb-solution="ch119-ex04-answer" data-mb-for="ch119-ex04">

**119.4 解。** 由命题 119.1，$\|d\|_{\rm cb}\le2\|E_{12}\|=2$。自伴输入 $a=E_{11}$ 给 $d(a)=E_{11}E_{12}-E_{12}E_{11}=E_{12}$，不是自伴矩阵。若 $L$ 自伴，$i[L,a]$ 对自伴 $a$ 必为自伴（取星会同时改变 $i$ 和交换子符号），故这种实现不可能。

</div>

<div data-mb-solution="ch119-ex05-answer" data-mb-for="ch119-ex05">

**119.5 解。** 因为 $P_sP_s^*$ 的唯一非零对角块为 $I+T_sT_s^*$，其范数为 $1+\|T_s\|^2$，故 $1+\|T_s\|^2\le(1+sD)^2$，移项除以 $s^2$ 得界。取 $s\to\infty$ 的有界子网使 $T_s/s$ 超弱趋于 $T$，范数下半连续给最终范数不超过 $D$。每个 $T_s/s$ 的交换子均精确等于 $d(a)$，而固定 $\pi(a)$ 的左右乘超弱连续，故极限的交换子仍为 $d(a)$。若 $D>0$ 且 $s$ 有限，右端 $\sqrt{D^2+2D/s}>D$，该不等式只保证趋近上界，不能直接证明任一有限 $s$ 已达到不超过 $D$ 的范数；紧性步骤正好补上此处。

</div>

## 第一百二十章

<div data-mb-solution="ch120-ex01-answer" data-mb-for="ch120-ex01">

**120.1 解。** 普通未归一化迹给 $\|A\|_1=6$、$\|A\|_2=\sqrt{4^2+2^2}=\sqrt{20}$、$\|A\|_\infty=4$，且 $6\ge\sqrt{20}\ge4$。由于 $n=4$，归一迹范数为 $\|A\|_{1,\tau}=6/4=3/2$、$\|A\|_{2,\tau}=\sqrt{20}/2=\sqrt5$、$\|A\|_{\infty,\tau}=4$，即 $3/2\le\sqrt5\le4$。不同方向来自迹是否归一化。

</div>

<div data-mb-solution="ch120-ex02-answer" data-mb-for="ch120-ex02">

**120.2 解。** $A$ 的奇异值为 $3,1$，故 $\|A\|_3=(27+1)^{1/3}=28^{1/3}$。将 $A$ 写为 $\operatorname{diag}(3,1)V^*$，其中 $V^*=\begin{pmatrix}0&1\\1&0\end{pmatrix}$。按定理 120.3 取
$$
B=28^{-2/3}\begin{pmatrix}0&9\\1&0\end{pmatrix}.
$$
其 $3/2$ 次幂奇异值之和为 $(9^{3/2}+1)/28=(27+1)/28=1$，所以 $\|B\|_{3/2}=1$；迹配对为 $28^{-2/3}(9\cdot3+1)=28^{1/3}$。

</div>

<div data-mb-solution="ch120-ex03-answer" data-mb-for="ch120-ex03">

**120.3 解。** von Neumann 迹不等式给最大值不超过 $4\cdot3+2\cdot2+1\cdot0=16$。取 $A=\operatorname{diag}(4,2,1)$、$B=\operatorname{diag}(3,2,0)$，直接达到十六。若 $B$ 改为 $\operatorname{diag}(0,2,3)$，奇异值（非增排列）仍为 $(3,2,0)$，但迹配对为 $4\cdot0+2\cdot2+1\cdot3=7<16$。同一奇异值列不能决定具体迹值。

</div>

<div data-mb-solution="ch120-ex04-answer" data-mb-for="ch120-ex04">

**120.4 解。** 正交投影的奇异值为 $r$ 个一和 $n-r$ 个零，所以 $\|P\|_p=r^{1/p}$ 对有限 $p$，$\|P\|_\infty=1$。由理想性质，$\|AP\|_p\le \|A\|_p\|P\|_\infty=\|A\|_p$。取非零 $A=P$，则 $AP=P$，等号成立。

</div>

<div data-mb-solution="ch120-ex05-answer" data-mb-for="ch120-ex05">

**120.5 解。** 因 $\operatorname{Tr}(B^*A)=\sum_{ij}\bar B_{ij} A_{ij}$，故 $B_{12}=2$、$B_{21}=i$，其余为零，即 $B=\begin{pmatrix}0&2\\i&0\end{pmatrix}$。其奇异值为 $2,1$。当输入空间范数为迹范数 $p=1$，对偶范数为 $\|B\|_\infty=2$；$p=2$ 时为 $\|B\|_2=\sqrt5$；$p=\infty$ 时为 $\|B\|_1=3$。注意系数 $-i$ 必须取共轭得到 $B_{21}=i$。

</div>

## 第一百二十一章

<div data-mb-solution="ch121-ex01-answer" data-mb-for="ch121-ex01">

**121.1 解。** 奇异值为 $(5,3,2,0)$。由命题 121.1，各个外幂范数依次为 $5,15,30,0$。任意秩二矩阵至多有两个非零奇异值，所以第三外幂及所有存在的更高外幂都为零，第二外幂非零；若矩阵维数恰为二，则第三外幂空间本身为零。

</div>

<div data-mb-solution="ch121-ex02-answer" data-mb-for="ch121-ex02">

**121.2 解。** $s(A)=s(B)=(2,1)$、$s(AB)=(2,2)$。$k=1$ 时 $2\le2\cdot2=4$；$k=2$ 时 $2\cdot2=4=(2\cdot2)(1\cdot1)$，全体乘积等号。几何上两组后一个奇异向量方向不同，故不能逐项界每个奇异值。$r=2$ 时左边为 $2^2+2^2=8$，右边为 $(2\cdot2)^2+(1\cdot1)^2=17$，幂次和不等式为严格。

</div>

<div data-mb-solution="ch121-ex03-answer" data-mb-for="ch121-ex03">

**121.3 解。** 两个矩阵均为 $\operatorname{diag}(3,1)$ 时，$\|A\|_4=\|B\|_4=(3^4+1^4)^{1/4}=82^{1/4}$，故右边为 $\sqrt{82}$。$AB=\operatorname{diag}(9,1)$ 的 Hilbert–Schmidt 范数为 $\sqrt{81+1}=\sqrt{82}$，确实取等。改 $B$ 为 $\operatorname{diag}(1,3)$ 后，右边不变，但 $AB=3I$，左边为 $\sqrt{18}<\sqrt{82}$。

</div>

<div data-mb-solution="ch121-ex04-answer" data-mb-for="ch121-ex04">

**121.4 解。** 直接计算
$$
A^*BA=\begin{pmatrix}2&4\\4&9\end{pmatrix}
$$
为正矩阵，因此迹范数等于迹 $2+9=11$，无需计算其奇异值。$B$ 算子范数为二，$\|A\|_2^2=1^2+2^2+0^2+1^2=6$，所以右边为十二，界严格成立。

</div>

<div data-mb-solution="ch121-ex05-answer" data-mb-for="ch121-ex05">

**121.5 解。** 指数倒数之和为 $1/2+1/4+1/4=1$。由推论 121.6，普通迹的绝对值不超过 $\|A\|_2\|B\|_4\|C\|_4$。两端除以 $n$，并用 $n^{-1/2}n^{-1/4}n^{-1/4}=n^{-1}$，即得归一迹公式。取 $A=B=C=I_n$，归一迹为一，各归一范数也都是一，取等。若左端改为普通迹，其值变成 $n$，右端仍是一；$n>1$ 就违背常数一。

</div>

## 第一百二十二章

<div data-mb-solution="ch122-ex01-answer" data-mb-for="ch122-ex01">

**122.1 解。** 非零投影的所有正幂均为自身，故对有限 $p$ 有 $\|e\|_p=t^{1/p}$，无穷指数为一。共轭指数有限时取 $b=t^{-1/q}e$，则 $\|b\|_q=1$ 且 $\tau(b^*e)=t^{1-1/q}=t^{1/p}$。若 $q=\infty$（即 $p=1$），取 $b=e$，配对值为 $t$，范数一。对于 $p=\infty$，$q=1$ 的上述公式取 $b=e/t$，配对值一。

</div>

<div data-mb-solution="ch122-ex02-answer" data-mb-for="ch122-ex02">

**122.2 解。** 写 $a=u|a|$ 极分解。由迹性质 $\tau(ab)=\tau(bu|a|)$，引理 122.1 给 $|\tau(ab)|\le\|bu\|\tau(|a|)\le\|b\|_\infty\|a\|_1$。取 $b=u^*$ 为收缩，$u^*u$ 为 $|a|$ 的支撑投影，于是 $\tau(au^*)=\tau(u^*u|a|)=\tau(|a|)$，达到上界。

</div>

<div data-mb-solution="ch122-ex03-answer" data-mb-for="ch122-ex03">

**122.3 解。** 本质上确界为一（每个靠近一的非空区间有正测度）。对 $0<\delta<1$，令 $b_\delta=\delta^{-1}1_{(1-\delta,1]}$，积分绝对值为一，配对
$$
\tau(b_\delta^*a)=\delta^{-1}\int_{1-\delta}^1t\,dt=1-\delta/2\to1.
$$
若存在 $\|b\|_1\le1$ 真正取到一，则 $1=|\int t\bar b(t)\,dt|\le\int t|b(t)|\,dt\le\int |b(t)|\,dt\le1$。这迫使 $\int(1-t)|b(t)|\,dt=0$，因 $1-t$ 在几乎处处严格正，故 $b=0$ 几乎处处，矛盾。没有取到上确界的元素。

</div>

<div data-mb-solution="ch122-ex04-answer" data-mb-for="ch122-ex04">

**122.4 解。** 非平凡投影 $e$ 在 $1-e$ 上谱值为零，$\log0$ 不是有限实数，不能得到有界的 $\log|a|$。正则化后 $e+\varepsilon1=(1+\varepsilon)e+\varepsilon(1-e)$，故
$$
(e+\varepsilon1)^z=(1+\varepsilon)^ze+\varepsilon^z(1-e).
$$
当 $z=it$，两个标量模均为一，因 $e$ 与 $1-e$ 为互补正交投影，乘其伴随得到单位，故是幺正算子。

</div>

<div data-mb-solution="ch122-ex05-answer" data-mb-for="ch122-ex05">

**122.5 解。** 记原迹范数为 $\|a\|_{p,0}$，则有限 $p$ 有 $\|a\|_{p,\tau}=c^{-1/p}\|a\|_{p,0}$，无穷范数不变。归一不等式给 $c^{-1}|\operatorname{Tr}_0(ab)|\le c^{-1/p-1/q}\|a\|_{p,0}\|b\|_{q,0}=c^{-1}\|a\|_{p,0}\|b\|_{q,0}$，约去 $c^{-1}$ 即证。指数单调方向不能直接照搬；取 $a=1$，$\|1\|_{p,0}=c^{1/p}$。若 $c>1$，此随有限 $p$ 增加而减小；$c<1$ 时方向相反。概率总质量一的假设正是归一比较的关键。

</div>

## 第一百二十三章

<div data-mb-solution="ch123-ex01-answer" data-mb-for="ch123-ex01">

**123.1 解。** 四个指数均为四，倒数之和为一，(123.2) 直接给第一式。对第二式，任取 $x\in M$ 且 $\|x\|_2\le1$，用三因子指数 $2,4,4$ 得 $|\tau(x^*ab)|\le\|x\|_2\|a\|_4\|b\|_4$。对 $x$ 取上确界，由 $L^2$ 范数的迹对偶表达式得到 $\|ab\|_2\le\|a\|_4\|b\|_4$。这里需要将标量迹估计通过对偶转成范数，不能直接把迹绝对值当作 $L^2$ 范数。

</div>

<div data-mb-solution="ch123-ex02-answer" data-mb-for="ch123-ex02">

**123.2 解。** $\theta=1/p_1=1/2$，所以 $p'_2=(1-\theta)3=3/2$、$p'_3=(1-\theta)6=3$。倒数 $2/3+1/3=1$。新的正元为 $H_2=h_2^{1/(1-\theta)}=h_2^2$、$H_3=h_3^2$，因此 $\tau(H_2^{3/2})=\tau(h_2^3)=1$、$\tau(H_3^3)=\tau(h_3^6)=1$，与归纳假设的归一化条件相容。

</div>

<div data-mb-solution="ch123-ex03-answer" data-mb-for="ch123-ex03">

**123.3 解。** 拆分
$$
x_ny_n-x_n'y_n'=(x_n-x_n')y_n+x_n'(y_n-y_n').
$$
由 (123.3)，其 $L^r$ 范数不超过 $\|x_n-x_n'\|_p\|y_n\|_q+\|x_n'\|_p\|y_n-y_n'\|_q$。两列差范数趋零，另外两个因子范数有界，因此整个上界趋零。这证明完成空间中的乘法与具体的 Cauchy 代表列无关。

</div>

<div data-mb-solution="ch123-ex04-answer" data-mb-for="ch123-ex04">

**123.4 解。** $\|f\|_2^2=\int_0^1t^{-1/2}\,dt=2$，所以 $\|f\|_2=\sqrt2$。平方 $f^2=t^{-1/2}$ 的 $L^1$ 范数也是二，因此 $\|f^2\|_1=\|f\|_2^2$，正好取等。若 $f^2$ 属于 $L^2$，则其平方积分应有限；但 $\int_0^1|f^2|^2\,dt=\int_0^1t^{-1}\,dt=\infty$，矛盾。可积指数的下降不是假设中的技术限制。

</div>

<div data-mb-solution="ch123-ex05-answer" data-mb-for="ch123-ex05">

**123.5 解。** 对 $x$ 在 $M$ 中时，取乘积 Hölder 指数 $\infty,p,p$ 得 $\|ax\|_p\le\|a\|_\infty\|x\|_p$；连续延拓后对全完成空间仍成立。若 $a$ 为幺正，$\|a\|_\infty=\|a^*\|_\infty=1$，故 $\|ax\|_p\le\|x\|_p=\|a^*ax\|_p\le\|ax\|_p$。乘以 $a^*$ 是左乘 $a$ 的逆（结合性来自定理 123.5），因此为等距满射。

</div>

## 第一百二十四章

<div data-mb-solution="ch124-ex01-answer" data-mb-for="ch124-ex01">

**124.1 解。** $1/p_\theta=(1/2)\cdot1+(1/2)\cdot(1/4)=5/8$，故 $p_\theta=8/5$。$1/q_\theta=(1/2)\cdot(1/2)+(1/2)\cdot0=1/4$，故 $q_\theta=4$，$q_\theta'=4/3$。中间映射范数不超过 $2^{1/2}8^{1/2}=4$。

</div>

<div data-mb-solution="ch124-ex02-answer" data-mb-for="ch124-ex02">

**124.2 解。** $q_\theta'=\infty$ 意味 $q_\theta=1$；由于 $q_j\ge1$，倒数都不超过一，而 $(1-\theta)/q_0+\theta/q_1=1$、两权严格正，必有 $q_0=q_1=1$。所以两个共轭指数均为无穷，用算子范数一的常函数 $b_z=b$ 就在两边界满足要求，避免把无穷乘以零写入幂指数。类似地，$p_\theta=\infty$ 时倒数线性组合为零，全部倒数非负，故 $p_0=p_1=\infty$；直接取 $a_z=a$。

</div>

<div data-mb-solution="ch124-ex03-answer" data-mb-for="ch124-ex03">

**124.3 解。** $y=E_{12}$ 的 $|y|=E_{22}$、$|y^*|=E_{11}$。用 $u=E_{12}$，
$$
\begin{pmatrix}E_{11}&E_{12}\\E_{21}&E_{22}\end{pmatrix}
=\begin{pmatrix}u\\1\end{pmatrix}E_{22}\begin{pmatrix}u^*&1\end{pmatrix}\ge0.
$$
归一迹下 $2\|y\|_1=2\tau(E_{22})=1$，右侧 $\tau(E_{11})+\tau(E_{22})=1$，确实取等。

</div>

<div data-mb-solution="ch124-ex04-answer" data-mb-for="ch124-ex04">

**124.4 解。** $\Phi(x)=x_{11}I$ 可写为 $E_{11}xE_{11}+E_{21}xE_{12}$，是两个 Kraus 形式的和，故完全正，且 $\Phi(I)=I$。但 $\tau(\Phi(E_{11}))=1$、$\tau(E_{11})=1/2$，不保迹。取 $x=E_{11}$，其归一 $p$ 范数为 $2^{-1/p}$（有限 $p$），而 $\Phi(x)=I$ 的范数为一，严格增大。

</div>

<div data-mb-solution="ch124-ex05-answer" data-mb-for="ch124-ex05">

**124.5 解。** $\Psi(x)=E_{11}xE_{11}+E_{12}xE_{21}$，故完全正。$\tau(\Psi(x))=\operatorname{Tr}(x)/2=\tau(x)$，所以保归一迹。但 $\Psi(I)=2E_{11}\ne I$，故不含幺。算子范数由 $\|I\|_\infty=1$ 增大为 $\|\Psi(I)\|_\infty=2$，因此不收缩。这与保迹映射在迹范数上的端点收缩没有矛盾。

</div>

## 第一百二十五章

<div data-mb-solution="ch125-ex01-answer" data-mb-for="ch125-ex01">

**125.1 解。** 对角期望为 $E_N(x)=\operatorname{diag}(1,4)$。归一迹平方范数给 $\|E_N(x)\|_2^2=(1+16)/2=17/2$、$\|x\|_2^2=(1+4+9+16)/2=15$，确实收缩。$y^*=\operatorname{diag}(2,-i)$，两边的迹只读取相同的对角项 $2$ 和 $-4i$，故 $\tau(y^*E_N(x))=\tau(y^*x)=(2-4i)/2=1-2i$。

</div>

<div data-mb-solution="ch125-ex02-answer" data-mb-for="ch125-ex02">

**125.2 解。** 因 $E_{N_1}$ 值域在 $N_1\subset N_2$，$E_{N_2}$ 固定它，所以 $E_{N_2}E_{N_1}=E_{N_1}$。反方向，对 $n\in N_1$ 和 $x\in M$，由第 58 章关系，
$$
\tau(n^*E_{N_1}E_{N_2}(x))=\tau(n^*E_{N_2}(x))=\tau(n^*x)=\tau(n^*E_{N_1}(x)).
$$
两像的差在 $N_1$，取测试元为该差，忠实性推出差为零。或者直接使用 $L^2$ 的嵌套正交投影关系。所有 $L^p$ 中的延拓有界且 $M$ 稠密，故等式连续延拓；$p=\infty$ 已是原等式。

</div>

<div data-mb-solution="ch125-ex03-answer" data-mb-for="ch125-ex03">

**125.3 解。** 归一迹下 $\|a_k\|_1\le\|a_k\|_2\le D/k$。对 $p=4$，谱序给 $\|a_k\|_4^4\le C^2\|a_k\|_2^2\le C^2D^2/k^2$，故 $\|a_k\|_4\le(CD)^{1/2}k^{-1/2}$。一般 $p>2$，
$$
\|a_k\|_p\le C^{1-2/p}D^{2/p}k^{-2/p}.
$$
当 $C=0$ 或 $D=0$ 时全部元素为零，公式亦相容。

</div>

<div data-mb-solution="ch125-ex04-answer" data-mb-for="ch125-ex04">

**125.4 解。** 含 $\alpha=1/3$ 的第 $k$ 级区间左端为 $\lfloor2^k/3\rfloor2^{-k}$，故相对位置 $\lambda_k$ 是 $2^k/3$ 的小数部分。$2^k$ 模三在 $1,2$ 交替，故 $\lambda_k$ 为 $1/3$ 或 $2/3$。无穷误差 $\max(\lambda_k,1-\lambda_k)=2/3$；平方误差为
$$
2^{-k}\big(\lambda_k(1-\lambda_k)^2+(1-\lambda_k)\lambda_k^2\big)
=2^{-k}\lambda_k(1-\lambda_k)=2^{-k}\cdot2/9.
$$
因此 $L^2$ 误差精确为 $2^{-k/2}\sqrt2/3$，尽管整个无穷范数误差保持不变。

</div>

<div data-mb-solution="ch125-ex05-answer" data-mb-for="ch125-ex05">

**125.5 解。** 记 $d_m=(E_1E_2)^m(a)-E_N(a)$，则 $\|d_m\|_2\le c^{2m-1}\|a\|_2$，且 $\|d_m\|_\infty\le2\|a\|_\infty$。对 $1\le p\le2$，有 $\|d_m\|_p\le c^{2m-1}\|a\|_2$。对 $p>2$，使用幂次比较得
$$
\|d_m\|_p\le(2\|a\|_\infty)^{1-2/p}\big(c^{2m-1}\|a\|_2\big)^{2/p}.
$$
两界对每个有限 $p$ 都趋零；$p\to\infty$ 时指数 $2/p$ 趋零，不能从这些界得到无穷范数的收敛。$L^2$ 小误差也可能集中于迹很小却保持较大算子范数的谱投影上，因此单独的 $L^2$ 算子界并不蕴含无穷范数界。

</div>

## 第一百二十六章

<div data-mb-solution="ch126-ex01-answer" data-mb-for="ch126-ex01">

**126.1 解。** $\|I_2\|_2^2=1$、$\|E_{11}\|_2^2=1/2$，故 $\|(a,b)\|_{2,\rho}^2=(1+1/2)/2=3/4$，其范数为 $\sqrt3/2$。$a+b=\operatorname{diag}(2,1)$、$a-b=\operatorname{diag}(0,1)$，两者迹平方值分别为 $5/2$ 与 $1/2$。于是 $\|F(a,b)\|_{2,\rho}^2=(5/2+1/2)/2=3/2$，范数 $\sqrt{3/2}$，比例为 $\sqrt2$。

</div>

<div data-mb-solution="ch126-ex02-answer" data-mb-for="ch126-ex02">

**126.2 解。** 当 $a=b=E_{11}$，$\|a+b\|_4^4=\tau(16E_{11})=8$，差为零；右边 $2^3(\tau(E_{11})+\tau(E_{11}))=8$，取等。若 $b=E_{22}$，$a+b=I$、$a-b=\operatorname{diag}(1,-1)$，故左侧为 $1+1=2$，右侧仍为八，严格小于。

</div>

<div data-mb-solution="ch126-ex03-answer" data-mb-for="ch126-ex03">

**126.3 解。** $\delta_4(1)=1-(1-1/16)^{1/4}=1-(15/16)^{1/4}$，简单下界为 $1/(4\cdot16)=1/64$。若两向量 $a_n,b_n$ 的迹四次范数均不超过一，且 $\|(a_n+b_n)/2\|_4\to1$，由 (126.2) 得 $\|(a_n-b_n)/2\|_4^4\le1-\|(a_n+b_n)/2\|_4^4\to0$，故 $\|a_n-b_n\|_4\to0$。

</div>

<div data-mb-solution="ch126-ex04-answer" data-mb-for="ch126-ex04">

**126.4 解。** $a=2E_{11},b=2E_{22}$ 在迹范数里各为一，距离二，中点 $I$ 仍为一，违反严格凸性；算子范数的 $a=I,b=\operatorname{diag}(1,-1)$ 各为一，距离二，中点为 $E_{11}$，范数仍为一，也不严格凸。然而 $M=\mathbb C$ 时归一迹为恒等，所有指数范数都化为复数绝对值，这是二维实 Hilbert 范数（或一维复 Hilbert），本身一致凸。所以端点的失效是一般情形的反例，并不是每种代数在端点都必然不一致凸。

</div>

<div data-mb-solution="ch126-ex05-answer" data-mb-for="ch126-ex05">

**126.5 解。** (126.2) 给 $\|(a-b)/2\|_3^3\le(\|a\|_3^3+\|b\|_3^3)/2-\|(a+b)/2\|_3^3\le8-1.8^3=8-5.832=2.168$。故 $\|a-b\|_3\le2(2.168)^{1/3}=4(1-0.9^3)^{1/3}$，约为 $2.59$。与普通三角不等式的四相比已有改进。

</div>

## 第一百二十七章

<div data-mb-solution="ch127-ex01-answer" data-mb-for="ch127-ex01">

**127.1 解。** $c_0$ 是趋零序列的空间，在上确界范数中闭且真包含于 $\ell^\infty$；例如常数一序列不属于 $c_0$。若 $x\in\ell^1$ 非零，则某个 $x_j\ne0$，取 $c_0$ 中仅第 $j$ 个坐标为一的序列即可得到对偶值 $x_j\ne0$，所以它的像分离点。这不违背引理 127.2，因为 $\ell^1$ 并不自反（例如它的单位基列无弱收敛子网到原空间：各坐标测试趋零迫使候选为零，但常数一的对偶测试恒为一，矛盾）。

</div>

<div data-mb-solution="ch127-ex02-answer" data-mb-for="ch127-ex02">

**127.2 解。** 对复标量 $\lambda$，$(\lambda y)^*=\bar\lambda y^*$，所以 $\tau((\lambda y)^*x)=\bar\lambda\tau(y^*x)$，参数映射共轭线性；无星的 $\tau(\lambda yx)=\lambda\tau(yx)$ 为线性。又 $y\mapsto y^*$ 在 $L^q$ 中共轭线性、等距、满射；前一配对正是将该映射与 $J_q$ 复合。因此两者的泛函范数相同，且其中一个参数映射满射则另一个也满射。

</div>

<div data-mb-solution="ch127-ex03-answer" data-mb-for="ch127-ex03">

**127.3 解。** 指数三满足第 126 章的 Clarkson 不等式，故 $L^3$ 一致凸，由 Milman–Pettis 自反。共轭指数为 $3/2$。命题 127.1 已给等距嵌入 $L^{3/2}\hookrightarrow(L^3)^*$，其像分离 $L^3$ 的非零元素；引理 127.2 因 $L^3$ 自反，给嵌入满射。故 $L^{3/2}$ 与自反空间 $L^3$ 的对偶等距同构，也自反。再次应用引理 127.2 至 $L^3\hookrightarrow(L^{3/2})^*$，得到满射。全过程完全不需要首先证明小指数的 Clarkson 界。

</div>

<div data-mb-solution="ch127-ex04-answer" data-mb-for="ch127-ex04">

**127.4 解。** 第 58、125 章表明 $E_N$ 在 $L^2$ 中是到 $K$ 的正交投影。对任意 $y\in K$，
$$
x-y=(x-E_N(x))+(E_N(x)-y).
$$
第一项与整个 $K$ 正交，第二项属于 $K$，于是
$$
\|x-y\|_2^2=\|x-E_N(x)\|_2^2+\|E_N(x)-y\|_2^2.
$$
第二项平方非负，且为零恰当 $y=E_N(x)$，故它是唯一的最小化元素。

</div>

<div data-mb-solution="ch127-ex05-answer" data-mb-for="ch127-ex05">

**127.5 解。** $(x_n)$ 为 $L^2([0,1])$ 中的正交归一序列。对任意 $y\in L^2$，Bessel 不等式给 $\sum_{n\ge1}|\langle y,x_n\rangle|^2\le\|y\|_2^2$，故单项配对趋零，即 $x_n$ 弱趋向零。但 $\|x_n\|_2=1$ 对所有 $n$ 成立，所以不范数收敛到零。定理 127.6 还要求 $\|x_n\|_2\to\|0\|_2=0$，而本例没有满足。

</div>

## 第一百二十八章

<div data-mb-solution="ch128-ex01-answer" data-mb-for="ch128-ex01">

**128.1 解。** 两个不同的一维子空间交为零，张成 $\mathbb C^2$，所以 $e\wedge f=0,e\vee f=I_2$，其迹之和为一，等于 $\tau(e)+\tau(f)=1/2+1/2$。但 $ef=\frac12\begin{pmatrix}1&1\\0&0\end{pmatrix}$ 非零且不自伴，不能是正交投影；真正的交投影为零。

</div>

<div data-mb-solution="ch128-ex02-answer" data-mb-for="ch128-ex02">

**128.2 解。** $|x|$ 为自身。阈值二的严格尾部仅含特征值四，故 $d_x(2)=1/4$。取 $e=\operatorname{diag}(0,1,1,1)$，范数 $\|xe\|=2$、迹缺口 $1/4$，由定理 128.2 为最小。阈值一的严格尾部含四和二，迹 $1/2$；若秩三投影满足 $\|xe\|\le1$，其缺口仅 $1/4$，违反该定理的必要性，所以不存在。

</div>

<div data-mb-solution="ch128-ex03-answer" data-mb-for="ch128-ex03">

**128.3 解。** $xe=2E_{11}E_{22}=0$，$yf=E_{12}$ 的范数为一。但 $xy(e\wedge f)=2E_{12}E_{22}=2E_{12}$，范数二，超过 $0\cdot1$。构造 $z=(1-e)y=E_{11}E_{12}=E_{12}$，右支撑为 $E_{22}$，故 $p=f\wedge(1-s_r(z))=E_{11}$。于是 $yp=0=eyp$，$\|xyp\|=0$，且 $\tau(1-p)=1/2\le\tau(1-e)+\tau(1-f)=1/2$。虽然邻域定义的阈值是正数，本例直接用所给投影的实际零范数说明中间像裁切的必要性。

</div>

<div data-mb-solution="ch128-ex04-answer" data-mb-for="ch128-ex04">

**128.4 解。** $x^*x=9E_{22}$、$xx^*=9E_{11}$，所以 $|x|=3E_{22}$、$|x^*|=3E_{11}$。当 $0<\varepsilon<3$ 时两者的尾部迹均为 $1/2$，当 $\varepsilon\ge3$ 时均为零。对于前一种阈值，尾投影分别为 $E_{22},E_{11}$，不同但迹相等。

</div>

<div data-mb-solution="ch128-ex05-answer" data-mb-for="ch128-ex05">

**128.5 解。** 固定 $\varepsilon>0$，因 $\alpha>0$，最终 $n^\alpha>\varepsilon$，故 $d_{x_n}(\varepsilon)=1/n\to0$，给测度收敛。有限 $p$ 时 $\|x_n\|_p^p=n^{\alpha p}/n=n^{\alpha p-1}$，所以 $\|x_n\|_p=n^{\alpha-1/p}$，趋零恰当 $\alpha<1/p$；等号时恒一，大于时发散。测度收敛本身无法区分这三个范数行为。

</div>

## 第一百二十九章

<div data-mb-solution="ch129-ex01-answer" data-mb-for="ch129-ex01">

**129.1 解。** $|a|=|\lambda|e$，故 $d_a(s)=t$ 当 $0<s<|\lambda|$，而 $d_a(s)=0$ 当 $s\ge|\lambda|$。条件 $a\in V(s,s)$ 等价于 $d_a(s)\le s$。若 $t<|\lambda|$，最小的合适阈值为 $s=t$；否则可取 $s=|\lambda|$ 且所有更小 $s<t$ 不合适。故 $d_{\rm m}(a,0)=\min(t,|\lambda|)$。

</div>

<div data-mb-solution="ch129-ex02-answer" data-mb-for="ch129-ex02">

**129.2 解。** 对给定 $\delta>0$，取整数 $N\ge1/\delta$，当 $n>N$ 时，$d_{x_n}(N)=1/n\le\delta$；当 $n\le N$，$|x_n|\le N$，尾部为零。因此统一阈值 $C=N$ 即满足测度有界。而 $\|x_n\|_\infty=n\to\infty$。又 $x_n\to0$ 在测度中，故以自身分别作为零列及测度有界列应用引理 129.3，得 $x_n^2\to0$ 在测度中；直接算其尾部也为 $1/n$（固定阈值下最终）。

</div>

<div data-mb-solution="ch129-ex03-answer" data-mb-for="ch129-ex03">

**129.3 解。** 当 $n,k\ge m$，在 $t\ge m^{-3}$ 时 $f(t)\le m$，两个截断相同，例外集测度至多 $m^{-3}$，所以测度 Cauchy。$f^2=t^{-2/3}$ 可积，$|f_n-f|^2\le f^2$ 且逐点趋零，由支配收敛 $(f_n)$ 在 $L^2$ 中 Cauchy，故测度完成元素属于 $\iota_2(L^2)$。若假设也由某个 $L^3$ 元素表示，可取 $L^\infty$ 中的 $L^3$ Cauchy 列 $g_n$ 与 $(f_n)$ 测度等价；于是对每个固定 $m$，$\min(|g_n|,m)\to f_m$ 在测度中（标量截断为 Lipschitz，且 $\min(f_n,m)=f_m$ 最终）。这些截断一致有界于 $m$，所以它们在 $L^3$ 中趋向 $f_m$：例如对任意 $\eta>0$，积分三次幂差可在差值不超过 $\eta$ 和超过 $\eta$ 两区域分别估计为 $\eta^3$ 与 $(2m)^3$ 乘例外测度。因此 $\|f_m\|_3\le\liminf_n\|g_n\|_3$，右边由于 Cauchy 性有限且不依赖 $m$。但
$$
\|f_m\|_3^3=\int_0^{m^{-3}}m^3\,dt+\int_{m^{-3}}^1t^{-1}\,dt
=1+3\log m\longrightarrow\infty,
$$
矛盾。故它不属于 $\iota_3(L^3)$。

</div>

<div data-mb-solution="ch129-ex04-answer" data-mb-for="ch129-ex04">

**129.4 解。** 对 $a\in M$，归一迹范数比较 $\|a\|_p\le\|a\|_q$ 使恒等映射延拓为收缩 $j_{q,p}:L^q\to L^p$。若 $x$ 由 $M$ 中的 $q$ 范数 Cauchy 列表示，则 $j_{q,p}(x)$ 用同一个列在 $p$ 完成中表示。因此 $\iota_p(j_{q,p}(x))=\iota_q(x)$。由 $\iota_q$ 单射，若 $j_{q,p}(x)=0$ 就推出 $x=0$，故 $j_{q,p}$ 也单射。

</div>

<div data-mb-solution="ch129-ex05-answer" data-mb-for="ch129-ex05">

**129.5 解。** 给定 $\varepsilon,\delta>0$，先由两列测度有界，选 $C\ge1$ 使每个 $x_k,y_n\in V(C,\delta/4)$。然后由 Cauchy 性取共同指标 $N$，使 $n,k\ge N$ 时两个差 $x_n-x_k,y_n-y_k\in V(\varepsilon/(2C),\delta/4)$。于是 $(x_n-x_k)y_n$ 和 $x_k(y_n-y_k)$ 都属于 $V(\varepsilon/2,\delta/2)$，和即 $x_ny_n-x_ky_k\in V(\varepsilon,\delta)$。测度 Cauchy 并不意味着算子范数有界，例 $n1_{[0,1/n]}$ 测度趋零而算子范数发散。因此必需的是这种统一尾部阈值而非统一算子范数界。

</div>

## 第一百三十章

<div data-mb-solution="ch130-ex01-answer" data-mb-for="ch130-ex01">

**130.1 解。** 任何在 $[\varepsilon,1]$ 上支撑的 $L^2$ 函数都在定义域内；这些函数随 $\varepsilon\downarrow0$ 逼近每个 $L^2$ 函数，故定义域稠密。若 $\xi_j\to\xi$ 且 $t^{-1}\xi_j\to\eta$ 于 $L^2$，对每个 $\varepsilon>0$，在 $[\varepsilon,1]$ 上乘 $t^{-1}$ 有界，故 $1_{[\varepsilon,1]}\eta=1_{[\varepsilon,1]}t^{-1}\xi$。令 $\varepsilon\downarrow0$，得 $\eta=t^{-1}\xi$ 几乎处处，因 $\eta\in L^2$，$\xi$ 属定义域并满足 $X\xi=\eta$，所以闭。$L^\infty$ 乘法代数在 $L^2$ 上为最大交换 von Neumann 代数（其交换方仍为自身），其幺正为模一函数乘法，保持定义域且与 $X$ 交换，所以隶属。$X$ 正，谱裁切为 $e_n=1_{[1/n,1]}$，缺口迹为 $1/n$，趋零。

</div>

<div data-mb-solution="ch130-ex02-answer" data-mb-for="ch130-ex02">

**130.2 解。** 定理的图投影估计仅使用 $p_nH\subset\mathcal D(X)$、$p_n\in M$ 和 $Xp_n$ 有界；交换方的幺正与两者均相容，受限图闭且图上第一坐标的支撑为 $p_n$，没有使用 $p_nX=Xp_n$。若 $q_n$ 不递增，选趋无穷的指标 $n_k$ 使 $\tau(1-q_{n_k})\le2^{-k}$，令 $r_j=\bigwedge_{k\ge j}q_{n_k}$。则 $r_j$ 递增且 $r_j\le q_{n_j}\le p_{n_j}$，故像在定义域中；迹缺口至多 $\sum_{k\ge j}2^{-k}\to0$。定理 130.5 给 $\bigcup_jr_jH$ 为图核。

</div>

<div data-mb-solution="ch130-ex03-answer" data-mb-for="ch130-ex03">

**130.3 解。** 定义列算子 $T:\mathbb C^d\to\mathbb C^{2d}$，$T=\binom{I}{A}$，其值域为图。$T^*T=I+A^*A$ 正可逆。到其值域的正交投影为
$$
G=T(T^*T)^{-1}T^*
=\begin{pmatrix}
R&RA^*\\ AR&ARA^*
\end{pmatrix},
\qquad R=(I+A^*A)^{-1}.
$$
直接计算 $G^*=G,G^2=G$，且固定 $T\xi$。其未归一化迹为 $\operatorname{Tr}R+\operatorname{Tr}(A^*AR)=\operatorname{Tr}((I+A^*A)R)=d$，所以归一于 $2d$ 维后为 $1/2$。

</div>

<div data-mb-solution="ch130-ex04-answer" data-mb-for="ch130-ex04">

**130.4 解。** $(Xp)(1-p)=X(p(1-p))=0$，故 $\ker(Xp)$ 包含 $(1-p)H$，右支撑 $s_r(Xp)$ 不超过 $p$。极分解左右支撑迹相等，从而 $\tau(s_\ell(Xp))=\tau(s_r(Xp))\le\tau(p)$。这无需 $p$ 和 $X$ 交换，因为仅在右侧裁切并从算子的核得到支撑包含。

</div>

<div data-mb-solution="ch130-ex05-answer" data-mb-for="ch130-ex05">

**130.5 解。** 令 $D_0=\bigcup_n p_nH$。由定理 130.5，$D_0$ 对 $X$ 和 $Y$ 都是图范数核。所以 $\mathcal G(X)$ 和 $\mathcal G(Y)$ 分别是受限图的闭包。但 $X|_{D_0}=Y|_{D_0}$，二者受限图完全相同，故其在 $H\oplus H$ 的闭包相同。两个闭算子的图相同，立即给第一坐标集合（定义域）相同，且每个该坐标对应的第二坐标相同，所以 $X=Y$。

</div>

## 第一百三十一章

<div data-mb-solution="ch131-ex01-answer" data-mb-for="ch131-ex01">

**131.1 解。** 有界 $X$ 的 $|X|$ 谱包含于 $[0,\|X\|]$，故 $n\ge\|X\|$ 时 $e_n(X)=1$，$Xe_n(X)=X$。谱裁切列最终恒为 $X$，与常序列等价，故 $j(X)$ 等于普通嵌入。若两个有界算子在测度完成中嵌入相同，原距离的非退化性已给二者相等；具体实现唯一性给出同样结论，并且排除另一个不同的闭无界隶属算子具有同一嵌入。

</div>

<div data-mb-solution="ch131-ex02-answer" data-mb-for="ch131-ex02">

**131.2 解。** 可数交投影的迹缺口满足
$$
\tau(1-p_j)\le\sum_{k\ge j}3^{-k}=\frac{3^{1-j}}2.
$$
$p_j$ 递增，其上确界的缺口迹由正规性为零，再由忠实性该上确界为单位。对 $k\ge j$，$p_j\le e_k$，故 $\|(a_{k+1}-a_k)p_j\|\le3^{-k}$，范数 Cauchy 后得到极限 $Xp_j$ 与 $a_jp_j$ 的距离不超过同一几何级数，即 $3^{1-j}/2$。

</div>

<div data-mb-solution="ch131-ex03-answer" data-mb-for="ch131-ex03">

**131.3 解。** 若 $\xi_n\in\mathcal D(X_0)$、$\xi_n\to0$ 且 $X_0\xi_n\to\zeta$，则对所有 $\eta\in\mathcal D(Y_0)$，$\langle\eta,\zeta\rangle=\lim_n\langle Y_0\eta,\xi_n\rangle=0$。由 $\mathcal D(Y_0)$ 稠密，$\zeta=0$，这恰是可闭判据。仅有原定义域稠密并不能推出伴随稠密，例如在 $\ell^2(\mathbb N)$ 的有限支撑向量上定义 $T\xi=(\sum_n n\xi_n)e_1$，定义域稠密，但 $\xi^{(n)}=e_n/n\to0$ 且 $T\xi^{(n)}=e_1$ 恒非零，所以不可闭。

</div>

<div data-mb-solution="ch131-ex04-answer" data-mb-for="ch131-ex04">

**131.4 解。** 对 $\xi\in L^2(0,1)$，有 $t^{-1/2}\xi\in L^2$ 必推出 $t^{-1/4}\xi\in L^2$（因为 $0<t\le1$）。因此 $\mathcal D(XX)=\{\xi:t^{-1/2}\xi\in L^2\}$，$XX$ 即乘以 $t^{-1/2}$ 的闭算子（同 130.1 的闭性证明），闭包不改变它。$X$ 的谱裁切 $Xe_n$ 为 $t^{-1/4}1_{\{t^{-1/4}\le n\}}$，逐项平方为 $t^{-1/2}1_{\{t^{-1/2}\le n^2\}}$，即 $XX$ 的谱截断子列（阈值 $n^2$）。故在测度完成中二者对应同一等价列，$j(\overline{XX})=j(X)^2$。

</div>

<div data-mb-solution="ch131-ex05-answer" data-mb-for="ch131-ex05">

**131.5 解。** $r_n$ 是 $z_n=(1-e_n)Yf_n$ 的右支撑，所以 $z_n(1-r_n)=0$。又 $p_n\le f_n$、$p_n\le1-r_n$，于是 $(1-e_n)Yp_n=(1-e_n)Yf_np_n=z_np_n=0$。故 $Yp_n$ 的像落在 $e_nH$ 内，即 $Yp_n=e_nYp_n$。$z_n$ 左支撑不超过 $1-e_n$，极分解给 $\tau(r_n)\le\tau(1-e_n)$。投影交界给 $\tau(1-p_n)\le\tau(1-f_n)+\tau(r_n)\le\tau(1-f_n)+\tau(1-e_n)$。若只选 $e_n\wedge f_n$，只能保证输入在两个谱裁切内，不能保证经 $Y$ 之后的向量仍在 $e_nH$ 内，故缺少足以控制 $X$ 作用的中间像条件。

</div>

## 第一百三十二章

<div data-mb-solution="ch132-ex01-answer" data-mb-for="ch132-ex01">

**132.1 解。** 对 $s>0$，$t^{-1/2}>s$ 当且仅当 $t<s^{-2}$。故 $D_X(s)=1$ 若 $0<s\le1$，而 $D_X(s)=s^{-2}$ 若 $s>1$。尾部积分给
$$
I_1(X)=\int_0^1 ds+\int_1^\infty s^{-2}\,ds=2,
$$
而
$$
I_2(X)=\int_0^1 2s\,ds+\int_1^\infty 2s\cdot s^{-2}\,ds
=1+\int_1^\infty 2/s\,ds=\infty.
$$
因此同一算子迹可积但不平方可积。

</div>

<div data-mb-solution="ch132-ex02-answer" data-mb-for="ch132-ex02">

**132.2 解。** $x_n=v|X|1_{[0,n]}(|X|)$，极分解的初始投影在 $|X|$ 支撑上恒一，故其绝对值为正算子 $|X|1_{[0,n]}(|X|)$。该谱函数把大于 $n$ 的谱值变成零，因此在正阈值 $t$ 以上恰保留原来的 $(t,n]$ 区间（$n\le t$ 时为空）。这些谱投影随 $n$ 递增到 $1_{(t,\infty)}(|X|)$，正规迹给 $d_{x_n}(t)\uparrow D_X(t)$。

</div>

<div data-mb-solution="ch132-ex03-answer" data-mb-for="ch132-ex03">

**132.3 解。** $D_X(s)=\min(1,1/s)$。由于距离不超过一，且 $0<s<1$ 时尾迹一大于 $s$，故 (132.2) 给距离一。对 $X/4$，尾部为 $\min(1,1/(4s))$；当 $s\le1/4$ 时尾迹一大于 $s$，在 $s>1/4$ 时要使 $1/(4s)\le s$，最小可行值为 $s=1/2$。因此其距离为 $1/2$，并不等于原距离乘以 $1/4$。该平移不变度量不是齐次范数。

</div>

<div data-mb-solution="ch132-ex04-answer" data-mb-for="ch132-ex04">

**132.4 解。** 对固定 $s>0$，随着 $n>s$，$D_{X_n}(s)=1/n\to0$，所以测度趋零。谱积分 $I_1(X_n)=n\cdot (1/n)=1$，而 $I_1(0)=0$，故 $0<\liminf I_1(X_n)=1$。依测度收敛允许较大值集中在越来越小的例外区域内，积分不一定同时收敛。

</div>

<div data-mb-solution="ch132-ex05-answer" data-mb-for="ch132-ex05">

**132.5 解。** $D_X(t)=1$ 若 $t<2$、$D_X(t)=0$ 若 $t\ge2$，故在 $t=2$ 从右连续。而闭尾 $\widetilde D_X(t)=\tau(1_{[t,\infty)}(|X|))$ 在 $t=2$ 的值是一，从 $t+\varepsilon>2$ 趋来的极限却是零。这说明 $D_X(t+\varepsilon)\to D_X(t)$ 由严格尾区间的递增极限保证；若把它替换成闭尾函数，在具有该谱原子的阈值上会失败。

</div>

## 第一百三十三章

<div data-mb-solution="ch133-ex01-answer" data-mb-for="ch133-ex01">

**133.1 解。** $I_p(X)=\int_0^1t^{-\alpha p}dt$，有限恰当 $\alpha p<1$，其值为 $(1-\alpha p)^{-1}$，故对应范数为 $(1-\alpha p)^{-1/p}$。若 $\alpha p=1$，对谱裁切 $Xe_n$，在 $t\ge n^{-1/\alpha}$ 时保留原函数，其 $p$ 次范数幂为
$$
\int_{n^{-1/\alpha}}^1 t^{-1}\,dt=\alpha^{-1}\log n\to\infty.
$$
范数 Cauchy 列必范数有界，所以该列不可能在 $p$ 范数中 Cauchy。

</div>

<div data-mb-solution="ch133-ex02-answer" data-mb-for="ch133-ex02">

**133.2 解。** 依次在 $(0,1/4)$、$(1/4,1/2)$、$(1/2,3/4)$、$(3/4,1)$ 上，分位值为 $5,2,2,0$。因此
$$
\|A\|_2^2=\int_0^1s_A(u)^2du
=\tfrac14(25+4+4+0)=33/4.
$$
故 $\|A\|_2=\sqrt{33}/2$。分位端点不影响积分。

</div>

<div data-mb-solution="ch133-ex03-answer" data-mb-for="ch133-ex03">

**133.3 解。** 该算子的尾部在 $s\le1$ 时为一、$s>1$ 时为 $s^{-2}$。对 $0<u<1$，满足尾部不超过 $u$ 的最小正阈值 $s=u^{-1/2}$，故 $s_X(u)=u^{-1/2}$。从分位积分，
$$
I_p(X)=\int_0^1u^{-p/2}\,du,
$$
有限恰当 $p<2$，且此时为 $(1-p/2)^{-1}$。与实际函数的积分相合。

</div>

<div data-mb-solution="ch133-ex04-answer" data-mb-for="ch133-ex04">

**133.4 解。** 对投影 $e$，当 $0<t<1$ 时 $D_e(t)=a$，当 $t\ge1$ 时为零。所以 $s_e(u)=1$ 当 $0<u<a$，而 $s_e(u)=0$ 当 $a\le u<1$。特别地 $u=a$ 时任意小正阈值都满足尾部不超过 $a$，故下确界零。若 $u>a$，$s_e(u)=0$，由命题 133.5，
$$
0\le s_{ef}(u+v)\le s_e(u)s_f(v)=0,
$$
所以分位值为零。

</div>

<div data-mb-solution="ch133-ex05-answer" data-mb-for="ch133-ex05">

**133.5 解。** 允许迹 $1/2$ 时，可丢去前两个坐标，取 $e=\operatorname{diag}(0,0,1,1)$，缺口为 $1/2$，剩余范数 $\|Ae\|=1$。若阈值低于一，则严格尾部至少包含三个正特征值，迹至少 $3/4>1/2$，由裁切等价不能达到更小值，故最小为一。若允许迹 $1/5$，每个非零投影的最小正迹为 $1/4>1/5$，于是只能选单位裁切 $e=I$，最小范数为五；也可由分位函数在 $0<u<1/4$ 上为五得到。

</div>

## 第一百三十四章

<div data-mb-solution="ch134-ex01-answer" data-mb-for="ch134-ex01">

**134.1 解。** $f=\frac12\begin{pmatrix}1&1\\1&1\end{pmatrix}$，故 $ef=\frac12\begin{pmatrix}1&1\\0&0\end{pmatrix}$，归一迹为 $1/4$。两投影像为不同的一维子空间，交为零，所以 $\tau(e\wedge f)=0$。引理 134.1 对 $u=v=1$ 给 $|\tau(ef)|=1/4\le\min(1/2,1/2)=1/2$；若右边用交迹零替代，就会给出错误的 $1/4\le0$。

</div>

<div data-mb-solution="ch134-ex02-answer" data-mb-for="ch134-ex02">

**134.2 解。** 每个分位区间 $((j-1)/n,j/n)$ 上两广义奇异值分别为 $s_j(X),s_j(Y)$，故
$$
\int_0^1s_X(u)s_Y(u)\,du=\frac1n\sum_j s_j(X)s_j(Y).
$$
左边迹配对是 $\tau(XY)=\operatorname{Tr}(XY)/n$。在 (134.1) 两边乘 $n$，恰恢复所给未归一化迹的不等式。普通的 $\operatorname{Tr}(B^*A)$ 形式只需以 $B^*$ 代替第一个因子，因为伴随的奇异值不变。

</div>

<div data-mb-solution="ch134-ex03-answer" data-mb-for="ch134-ex03">

**134.3 解。** $3/8=1/4+1/8$，先取全部最大的奇异值五，再取第二个区间的一半，所以 $K_{3/8}(A)=5/4+2/8=3/2$。选 $Y=\operatorname{diag}(1,1/2,0,0)$，则 $\|Y\|_\infty=1$、$\|Y\|_1=(1+1/2)/4=3/8$，而 $\tau(AY)=(5+1)/4=3/2$，达到最优值。第二谱块使用部分权重而非投影。

</div>

<div data-mb-solution="ch134-ex04-answer" data-mb-for="ch134-ex04">

**134.4 解。** 第 133 章已知 $s_X(u)=u^{-1/2}$，所以 $K_t(X)=\int_0^t u^{-1/2}\,du=2\sqrt t$。取有界测试函数 $Y=1_{(0,t)}$，其无穷范数一、迹范数为 $t$，迹配对 $\tau(XY)=\int_0^t x^{-1/2}\,dx=2\sqrt t$，达到最优上确界。

</div>

<div data-mb-solution="ch134-ex05-answer" data-mb-for="ch134-ex05">

**134.5 解。** 两个秩一投影归一迹均为 $1/2$，所以 $K_t(e)=K_t(f)=\min(t,1/2)$。$e+f=I_2$，$K_t(e+f)=t$。于是三角界为 $t\le2\min(t,1/2)$：若 $t\le1/2$，为 $t\le2t$；若 $1/2<t\le1$，为 $t\le1$。在给定范围 $t>0$ 内，仅 $t=1$ 取等。

</div>

## 第一百三十五章

<div data-mb-solution="ch135-ex01-answer" data-mb-for="ch135-ex01">

**135.1 解。** 投影的分位值在 $0<u<t$ 为一、$t\le u<1$ 为零，因此 $W_p(e)=\sup_{u<t}u^{1/p}=t^{1/p}$。如果 $p\ge1$ 有对应强范数，也为 $\tau(e)^{1/p}=t^{1/p}$，故这个例子中强弱范数相等。

</div>

<div data-mb-solution="ch135-ex02-answer" data-mb-for="ch135-ex02">

**135.2 解。** 谱尾 $D_X(s)=\min(1,s^{-2})$，故 $\sup_s s D_X(s)^{1/2}=1$，即 $W_2(X)=1$。另一方面，$\|X\|_1=\int_0^1t^{-1/2}\,dt=2$。(135.4) 的常数 $(2/(2-1))^{1}=2$，恰达到。平方迹幂 $\int_0^1t^{-1}\,dt$ 发散，因此不属于强 $L^2$。

</div>

<div data-mb-solution="ch135-ex03-answer" data-mb-for="ch135-ex03">

**135.3 解。** $t^{-1/4}$ 的谱尾为 $\min(1,s^{-4})$，故 $W_4(X)=W_4(Y)=1$。乘积为 $t^{-1/2}$，其 $W_2=1$。弱 Hölder 的右侧为 $2^{1/2}$，的确控制左边一，但未取等。若用强 $L^4$，两个输入的四次积分均为 $\int_0^1dt/t=\infty$，它们都不属于该空间，故强 Hölder 无法提供有限的乘积 $L^2$ 范数界。

</div>

<div data-mb-solution="ch135-ex04-answer" data-mb-for="ch135-ex04">

**135.4 解。** $X_n=n^\alpha e_n$，其中 $\tau(e_n)=1/n$。投影弱范数及齐次性给 $W_p(X_n)=n^\alpha n^{-1/p}=n^{\alpha-1/p}$。恰当 $\alpha<1/p$ 时趋零，等于 $1/p$ 时恒一，大于时发散。另一方面固定阈值 $s>0$，最终 $n^\alpha>s$，$D_{X_n}(s)=1/n\to0$，所以这些情况全部都在测度中趋零。

</div>

<div data-mb-solution="ch135-ex05-answer" data-mb-for="ch135-ex05">

**135.5 解。** 由尾界 $D_{X_n-X_m}(\varepsilon)\le\varepsilon^{-p}W_p(X_n-X_m)^p$，准范数 Cauchy 推出测度 Cauchy；测度代数完备给 $X$ 使 $X_m\to X$。固定 $n$ 后 $X_n-X_m\to X_n-X$，下半连续性给 $W_p(X_n-X)\le\liminf_m W_p(X_n-X_m)$。再使用原 Cauchy 条件让 $n\to\infty$，得到弱准范数趋零，并由准三角证明 $X$ 的弱准范数有限。仅凭测度收敛不足：上一题的 $\alpha=1/p$ 情形测度趋零而弱准范数恒一，正好展示两种收敛的区别。这里利用的是比测度 Cauchy 更强的原准范数 Cauchy 条件。

</div>

## 第一百三十六章

<div data-mb-solution="ch136-ex01-answer" data-mb-for="ch136-ex01">

**136.1 解。** 写 $a=a^\circ+\varphi(a)1$、$b=b^\circ+\varphi(b)1$；期望展开中两个中心化乘积由自由性为零，单个中心化项也为零，所以 $\varphi(ab)=\varphi(a)\varphi(b)$。对 $aba$，先将 $b$ 中心化：
$$
\varphi(aba)=\varphi(a b^\circ a)+\varphi(b)\varphi(a^2).
$$
把左右 $a$ 都展开为 $a^\circ+\varphi(a)$，第一项中的交替中心化三因子、两个中心化因子及孤立 $b^\circ$ 的期望均零，所以 $\varphi(aba)=\varphi(b)\varphi(a^2)$。不需要额外的迹条件。

</div>

<div data-mb-solution="ch136-ex02-answer" data-mb-for="ch136-ex02">

**136.2 解。** 三阶展开八个词，纯词为 $x^3,y^3$。$x^2y,xy^2,yx^2,y^2x$ 可按两子代数乘积公式计算，其中至少一个单独因子的期望为零，故都为零。其余交替词 $xyx,yxy$ 全部中心化，且相邻指标均不同，由自由条件均取零。只剩两纯词所给的期望。

</div>

<div data-mb-solution="ch136-ex03-answer" data-mb-for="ch136-ex03">

**136.3 解。** 由于态为正，$\varphi(a^*)=\overline{\varphi(a)}=0$，所以 $a^*,b$ 来自不同标签且中心化，$\varphi(a^*b)=0$。GNS 公式给 $\langle\Lambda(a),\Lambda(b)\rangle=\varphi(a^*b)=0$。反向不成立：取经典独立的两个 Rademacher 变量 $x,y$，分别产生的函数代数的中心化元素都是相应变量的标量倍数，故二阶正交。但 $xyxy=x^2y^2=1$，期望一，违反自由交替四词条件。

</div>

<div data-mb-solution="ch136-ex04-answer" data-mb-for="ch136-ex04">

**136.4 解。** 自伴幺正有 $x^2=y^2=1$，故 $v_x=v_y=1$、$\varphi(x^4)=\varphi(y^4)=1$。由推论 136.5，二阶矩为二、四阶矩为 $1+1+4=6$。又 $x^*=x,y^*=y$，所以 $\varphi(xyx^*y^*)=\varphi(xyxy)=0$（全中心化且交替）。

</div>

<div data-mb-solution="ch136-ex05-answer" data-mb-for="ch136-ex05">

**136.5 解。** 两个 Rademacher 变量均值为零，经典独立给 $\varphi(xy)=\varphi(x)\varphi(y)=0$。又 $xyx=x^2y=y$，期望也零。但是 $xyxy=x^2y^2=1$ 的期望为一，而自由条件要求对来自两不同代数且相邻交替的四个中心化因子给零。因此它们不是自由独立。

</div>

## 第一百三十七章

<div data-mb-solution="ch137-ex01-answer" data-mb-for="ch137-ex01">

**137.1 解。** 令 $\alpha=\varphi_i(a),\beta=\varphi_j(b)$，$h=\pi_i(a^\circ)\Omega_i,k=\pi_j(b^\circ)\Omega_j$。第一步 $\lambda_j(b)\Omega=\beta\Omega+k$。因 $j\ne i$，$\Omega$ 和 $k$ 属于 $\mathcal H(i)$，用 (137.2) 得
$$
\lambda_i(a)\lambda_j(b)\Omega
=\alpha\beta\Omega+\beta h+\alpha k+h\otimes k.
$$
前三种长度分别为零、一、二，长度一中两标签正交，长度二也是另外一个正交子空间，因此真空期望是 $\alpha\beta$，符合两因子矩公式。

</div>

<div data-mb-solution="ch137-ex02-answer" data-mb-for="ch137-ex02">

**137.2 解。** 因 $\lambda_i$ 是星表示，$\lambda_i(a)\lambda_i(b)=\lambda_i(ab)$，故 $\lambda_i(a)\lambda_i(b)\Omega=\varphi_i(ab)\Omega+\pi_i((ab)^\circ)\Omega_i$（长度一向量嵌入约化词空间）。真空部分是乘积的期望，长度一为其中心化部分。相同标签不能连续张量拼接，而是由 $\pi_i$ 在同一个 $H_i$ 中作乘法合并；式 (137.1) 中根本没有 $(i,i)$ 的长度二子空间。

</div>

<div data-mb-solution="ch137-ex03-answer" data-mb-for="ch137-ex03">

**137.3 解。** GNS 内积由 $\varphi_1((a,b)^*(c,d))=\bar a c$ 给出，零长度空间为 $0\oplus\mathbb C$，商后完备为 $H_1=\mathbb C$，循环向量一。故 $H_1^\circ=0$，$\pi_1(a,b)$ 是乘以 $a$ 的标量。于是 $\lambda_1(a,b)=aI_\mathcal H$，所有 $(0,b)$ 被杀掉，含第一标签的非空张量空间也为零，所以该副本只贡献标量（减少自由积实际上由第二副本生成）。

</div>

<div data-mb-solution="ch137-ex04-answer" data-mb-for="ch137-ex04">

**137.4 解。** $\varphi(u)=\varphi(v)=0$，因为两个标准生成元都不是群单位元。$uvu^*v^*$ 是非空约化群词（交替出自两个循环因子且没有消去），不等于单位，故期望零。而 $uvv^*u^*=uu^*=1$，故期望一。这个词中相邻 $v,v^*$ 属于同一个子代数，不满足自由独立的相邻标签不同条件；直接使用自由条件判零是错误的。

</div>

<div data-mb-solution="ch137-ex05-answer" data-mb-for="ch137-ex05">

**137.5 解。** 首先 $\|bc\Omega\|^2=\varphi(c^*b^*bc)$。由迹循环，等于 $\varphi(bcc^*b^*)$。因 $0\le cc^*\le\|c\|^2I$，夹乘得到 $0\le bcc^*b^*\le\|c\|^2bb^*$，故期望不超过 $\|c\|^2\varphi(bb^*)=\|c\|^2\varphi(b^*b)=0$。所以 $bc\Omega=0$。循环向量给这些测试的 $c\Omega$ 稠密，因而 $b=0$。若没有迹性质，通常无法交换 $\varphi(c^*b^*bc)$ 为 $\varphi(bcc^*b^*)$，也不能由 $\varphi(b^*b)=0$ 推出 $\varphi(bb^*)=0$；因此单凭循环性和向量态并不能完成忠实性证明。

</div>

## 第一百三十八章

<div data-mb-solution="ch138-ex01-answer" data-mb-for="ch138-ex01">

**138.1 解。** $Se_0=e_1$，所以 $S^2e_0=e_2+e_0$。进一步 $S^3e_0=(e_3+e_1)+e_1=e_3+2e_1$。再作用一次得 $S^4e_0=(e_4+e_2)+2(e_2+e_0)=e_4+3e_2+2e_0$。故二、三、四阶真空矩分别为 $1,0,2$，与 Catalan 数一致。

</div>

<div data-mb-solution="ch138-ex02-answer" data-mb-for="ch138-ex02">

**138.2 解。** 命题 138.1 给 $\ell(h)^*\ell(h)=\langle h,h\rangle I=I$。但 $\ell^*\Omega=0$，所以 $\ell\ell^*\Omega=0$，其真空期望为零而单位的真空期望为一，故 $\ell\ell^*\ne I$。这样两个因子不交换；将展开简化为普通二项式会将合法的 $\ell^*\ell$ 与在真空上为零的 $\ell\ell^*$ 混在一起，改变矩值。

</div>

<div data-mb-solution="ch138-ex03-answer" data-mb-for="ch138-ex03">

**138.3 解。** 首次回到零可发生在第 $2,4,6$ 步。对应第一个上步与匹配下步之间有 $0,2,4$ 步，其余部分有 $4,2,0$ 步。因此按 Dyck 路径递推共有 $C_0C_2+C_1C_1+C_2C_0=1\cdot2+1\cdot1+2\cdot1=5$ 条。公式 $\binom{6}{3}/4=20/4=5$ 与之相同。

</div>

<div data-mb-solution="ch138-ex04-answer" data-mb-for="ch138-ex04">

**138.4 解。** 写 $h=3\hat h$，单位 $\hat h$。算子为 $S(h)=3S(\hat h)$，故范数为六、方差 $3^2C_1=9$、四阶矩 $3^4C_2=162$，谱为 $[-6,6]$。缩放后的概率密度为
$$
\frac1{18\pi}\sqrt{36-t^2}\,1_{[-6,6]}(t)\,dt.
$$

</div>

<div data-mb-solution="ch138-ex05-answer" data-mb-for="ch138-ex05">

**138.5 解。** $G(\zeta)=\zeta^{-1}F(\zeta^{-2})$，且 $F=1+zF^2$，代入得 $G=\zeta^{-1}(1+G^2)$，即 $\zeta G=1+G^2$。又预解级数使 $G(\zeta)=1/\zeta+O(\zeta^{-3})$ 当正实 $\zeta\to+\infty$。二次方程两根为 $(\zeta\pm\sqrt{\zeta^2-4})/2$，加号根随 $\zeta$ 线性增长而减号根趋于零且与 $1/\zeta$ 渐近一致。预解变换在 $\zeta>2$ 连续，两根不相交，故整个区间须选减号。

</div>

## 第一百三十九章

<div data-mb-solution="ch139-ex01-answer" data-mb-for="ch139-ex01">

**139.1 解。** 四个位置共有两个非交叉配对 $(1,2)(3,4)$ 和 $(1,4)(2,3)$，而 $(1,3)(2,4)$ 交叉。对标签 $(i,i,j,j)$，仅分离配对 $(1,2)(3,4)$ 标签匹配，故期望一。对 $(i,j,i,j)$，唯一标签匹配的配对交叉，故期望零。对 $(i,j,j,i)$，仅嵌套配对 $(1,4)(2,3)$ 标签匹配，故期望一。

</div>

<div data-mb-solution="ch139-ex02-answer" data-mb-for="ch139-ex02">

**139.2 解。** 首标签 $i$ 能与第 $4,5,6$ 位匹配。配第4位，内部词 $S_j^2$ 和外部词 $S_i^2$ 的期望均为一，贡献一。配第5位，内部长度三及外部长度一均为奇数，故零。配第6位，内部词为 $S_j^2S_i^2$，由上一题期望一，外部为空词期望一，再贡献一。总矩为二。

</div>

<div data-mb-solution="ch139-ex03-answer" data-mb-for="ch139-ex03">

**139.3 解。** 因 $\eta\in\mathcal F(i)$，$\ell(e_i)^*\eta=0$，所以 $S_i\eta=e_i\otimes\eta$。再次作用得 $S_i^2\eta=e_i\otimes e_i\otimes\eta+\eta$（$\|\mathrm e_i\|=1$）。真空态的 $S_i^2$ 期望为一，故中心化后的作用只剩 $e_i\otimes e_i\otimes\eta$，首标签为 $i$ 且前置长度二。这正是一般中心化多项式把 $\mathcal F(i)$ 送进非空首标签 $i$ 空间的实例。

</div>

<div data-mb-solution="ch139-ex04-answer" data-mb-for="ch139-ex04">

**139.4 解。** $Z=S((e_1+2e_2-2e_3)/3)$，由于方向正交，括号中向量平方范数为 $(1+4+4)/9=1$。故定理 138.3 给方差一的半圆分布、范数二，而第六阶矩为 Catalan 数 $C_3=5$。这里的系数全为实数，故可把线性和写成一个创建加消去算子。

</div>

<div data-mb-solution="ch139-ex05-answer" data-mb-for="ch139-ex05">

**139.5 解。** $\ell(ih)=i\ell(h)$，其伴随为 $-i\ell(h)^*$，故 $S(ih)=i(\ell(h)-\ell(h)^*)$；而 $iS(h)=i(\ell(h)+\ell(h)^*)$。它们差为 $-2i\ell(h)^*$，对非零 $h$ 不为零。对 $h,k$，$S(k)\Omega=k$，作用 $S(h)$ 得 $h\otimes k+\langle h,k\rangle\Omega$，所以 $\varphi(S(h)S(k))=\langle h,k\rangle$，正交时为零。

</div>

## 第一百四十章

<div data-mb-solution="ch140-ex01-answer" data-mb-for="ch140-ex01">

**140.1 解。** 标签 $2$ 仅在 $b$ 处出现，而且 $\varphi(b)=0$，所以直接应用引理 140.1 就得到零。也可合并同一代数中的 $cd$ 得 $\varphi(ab(cd))$，再将 $a,cd$ 分别展开为中心化部分加标量，所有展开项均含单个中心化的 $b$，自由交替项和更短词的期望皆零。

</div>

<div data-mb-solution="ch140-ex02-answer" data-mb-for="ch140-ex02">

**140.2 解。** 词 $xyyzzx$ 的相同标签对为 $(1,6),(2,3),(4,5)$，所有对不交叉，所以由引理 140.2，期望 $\varphi(x^2)\varphi(y^2)\varphi(z^2)=1$。词 $xyzyzx$ 的对为 $(1,6),(2,4),(3,5)$，其中 $(2,4)$ 与 $(3,5)$ 交叉（$2<3<4<5$），故期望为零。

</div>

<div data-mb-solution="ch140-ex03-answer" data-mb-for="ch140-ex03">

**140.3 解。** 归一化为 $N^{-2}$。单标签词共有 $N$ 项，每项四阶矩 $a_4$；两标签恰各出现两次的词中，非交叉配对有 $C_2=2$ 种，每种分配不同标签有 $N(N-1)$ 方式，每项期望为一。其他词有唯一标签或交叉配对，期望为零。因此
$$
\varphi(Z_N^4)=\frac{Na_4+2N(N-1)}{N^2}
=2+\frac{a_4-2}{N}\longrightarrow2.
$$

</div>

<div data-mb-solution="ch140-ex04-answer" data-mb-for="ch140-ex04">

**140.4 解。** 展开三阶和，任何含多个标签的词都有某个标签只出现一次，故期望为零。其余 $N$ 项为 $x_j^3$，每项期望 $\gamma$，所以
$$
\varphi(Z_N^3)=N^{-3/2}N\gamma=\gamma/\sqrt N.
$$
若 $\gamma=0$，对每个 $N$ 三阶矩都精确为零，不必等到极限。

</div>

<div data-mb-solution="ch140-ex05-answer" data-mb-for="ch140-ex05">

**140.5 解。** 对任意 $T>2R$，Markov 不等式给
$$
\nu(\{|t|\ge T\})\le T^{-2m}\int t^{2m}\,d\nu
\le(4R^2/T^2)^m.
$$
让 $m\to\infty$，右侧趋零，故该尾部测度零。再让 $T\downarrow2R$，得到支撑在 $[-2R,2R]$。若只有二阶矩有限上界，则只能得尾部不超过某个常数乘 $T^{-2}$，不能对固定 $T$ 让阶数趋无穷从而推出尾部精确为零。例如任何非退化高斯分布均有有限二阶矩却支撑整个实轴。

</div>

## 第一百四十一章

<div data-mb-solution="ch141-ex01-answer" data-mb-for="ch141-ex01">

**141.1 解。** 分块大小类型和计数依次为：$(4)$ 一个，$(3,1)$ 四个（选择单点即可），$(2,2)$ 两个（两个非交叉配对，第三个配对交叉），$(2,1,1)$ 六个（选唯一二元块的两个位置即可，单点不会产生交叉），$(1,1,1,1)$ 一个。因此
$$
m_4=\kappa_4+4\kappa_3\kappa_1+2\kappa_2^2+6\kappa_2\kappa_1^2+\kappa_1^4.
$$
总计十四个非交叉分拆。

</div>

<div data-mb-solution="ch141-ex02-answer" data-mb-for="ch141-ex02">

**141.2 解。** $\kappa_1=m_1=0$，低阶矩公式给 $\kappa_2=m_2=3$、$\kappa_3=m_3=2$。四阶为 $m_4=\kappa_4+2\kappa_2^2$，故 $\kappa_4=25-2\cdot9=7$。

</div>

<div data-mb-solution="ch141-ex03-answer" data-mb-for="ch141-ex03">

**141.3 解。** 由中心化和幂次关系 $m_1=m_3=0,m_2=m_4=1$，所以 $\kappa_1=0,\kappa_2=1,\kappa_3=0,\kappa_4=1-2=-1$。标准半圆分布只有二阶非零累积量而四阶累积量为零（且四阶矩为二），所以该 Bernoulli 变量不是标准半圆。

</div>

<div data-mb-solution="ch141-ex04-answer" data-mb-for="ch141-ex04">

**141.4 解。** 方程为 $\zeta=1/G+c$，即 $G(\zeta)=1/(\zeta-c)$。形式 Laurent 展开为 $\sum_{n\ge0}c^n\zeta^{-n-1}$，故 $m_n=c^n$。若 $c$ 实数，这是 $c$ 处的单位点质量的矩序列（也等于常数自伴变量 $c1$ 的谱分布）。

</div>

<div data-mb-solution="ch141-ex05-answer" data-mb-for="ch141-ex05">

**141.5 解。** 此时 $C(z)=vz^2$，故 (141.2) 给 $M(z)=1+v z^2M(z)^2$。比较系数，$m_1=0$，$m_2=v$，$m_3=0$，$m_4=2v m_2=2v^2$，$m_5=0$，$m_6=v(2m_4+m_2^2)=5v^3$。这些系数由常数项为一的形式级数方程递归唯一决定，仅需代数幂级数运算及累积量假设，不依赖证明先存在某个实现它们的算子模型。若要识别为实际概率分布，则可另用第 138 章的半圆模型验证。

</div>

## 第一百四十二章

<div data-mb-solution="ch142-ex01-answer" data-mb-for="ch142-ex01">

**142.1 解。** 展开三阶累积量，每项若至少有一个标量乘单位参数就因命题 142.1 为零，故只剩 $\kappa_3(a,b,c)$。二阶的非交叉分拆为单块和两个单点，所以
$$
\kappa_2(a,b)=\varphi(ab)-\varphi(a)\varphi(b).
$$

</div>

<div data-mb-solution="ch142-ex02-answer" data-mb-for="ch142-ex02">

**142.2 解。** 分拆必须为单块，或恰有两块且 $2,3$ 位于不同块。单块为 $1234$；两个块的非交叉可能是 $2|134$、$3|124$、$12|34$（$13|24$ 是交叉，而 $14|23$ 未分离 $2,3$；单点为 $1$ 或 $4$ 也未分离）。故
$$
\kappa_3(a,bc,d)=\kappa_4(a,b,c,d)
+\kappa_1(b)\kappa_3(a,c,d)+\kappa_1(c)\kappa_3(a,b,d)
+\kappa_2(a,b)\kappa_2(c,d).
$$

</div>

<div data-mb-solution="ch142-ex03-answer" data-mb-for="ch142-ex03">

**142.3 解。** 纯标签非零项必须由两个二元块组成，因为中心化时单点因子为零，混合块因自由性为零。词 $xyxy$ 的同标签配对 $13|24$ 交叉，故其矩为零。词 $xyyx$ 的配对 $14|23$ 非交叉，唯一贡献 $\kappa_2(x,x)\kappa_2(y,y)=st$，故矩为 $st$。

</div>

<div data-mb-solution="ch142-ex04-answer" data-mb-for="ch142-ex04">

**142.4 解。** 记 $\alpha_i=\varphi(a_i)$、$\beta_i=\varphi(b_i)$。纯标签非交叉分拆只有全单点、$13|2|4$ 与 $1|24|3$；两纯标签二元块同时出现时交叉。于是
$$
\begin{aligned}
\varphi(a_1b_1a_2b_2)
&=\alpha_1\alpha_2\beta_1\beta_2
+(\varphi(a_1a_2)-\alpha_1\alpha_2)\beta_1\beta_2\\
&\quad+(\varphi(b_1b_2)-\beta_1\beta_2)\alpha_1\alpha_2\\
&=\varphi(a_1a_2)\beta_1\beta_2
+\varphi(b_1b_2)\alpha_1\alpha_2
-\alpha_1\alpha_2\beta_1\beta_2.
\end{aligned}
$$

</div>

<div data-mb-solution="ch142-ex05-answer" data-mb-for="ch142-ex05">

**142.5 解。** 对 $a\in A_1\cap A_2$，令 $c=a-\varphi(a)1$，则 $c^*$ 也中心化。指定 $c^*$ 来自 $A_1$、$c$ 来自 $A_2$，由自由独立得到 $\varphi(c^*c)=0$，忠实性给 $c=0$。含幺性又保证 $\mathbb C1$ 包含于交集。若不忠实，取 $A=\mathbb C\oplus\mathbb C$，$\varphi(z,w)=z$，令两个带不同标签的子代数均为 $A$。任何中心化元素第一分量为零，因此任何非空中心化词第一分量为零，它们满足自由独立定义，但交集为整个 $A$，不止标量。

</div>

## 第一百四十三章

<div data-mb-solution="ch143-ex01-answer" data-mb-for="ch143-ex01">

**143.1 解。** 由尺度、平移与加法公式，
$$
\kappa_1=3\cdot2-2(-1)+5=13,\qquad
\kappa_2=3^2\cdot3+(-2)^2\cdot2=35,\qquad
\kappa_3=3^3\cdot4+(-2)^3\cdot1=100.
$$
负尺度在三阶产生负号。

</div>

<div data-mb-solution="ch143-ex02-answer" data-mb-for="ch143-ex02">

**143.2 解。** $H_\mu(z)=z+m_1z^2+m_2z^3+O(z^4)$。令逆函数 $h(w)=w+Aw^2+Bw^3+O(w^4)$；比较 $H_\mu(h(w))=w$ 的二、三阶系数得 $A+m_1=0$ 和 $B+2Am_1+m_2=0$，即
$$
h(w)=w-m_1w^2+(2m_1^2-m_2)w^3+O(w^4).
$$
故 $1/h(w)-1/w=m_1+(m_2-m_1^2)w+O(w^2)$。因此 $R_\mu(0)=m_1$、$R_\mu'(0)=m_2-m_1^2$，与一阶、二阶自由累积量相符。

</div>

<div data-mb-solution="ch143-ex03-answer" data-mb-for="ch143-ex03">

**143.3 解。** 两变量均有二阶与四阶矩等于一。由 143.4 节公式，和变量二阶矩为二，四阶矩为 $1+1+4=6$。经典独立均匀随机符号之和取 $-2,0,2$，概率分别 $1/4,1/2,1/4$，二阶矩为二，四阶矩为八。故两种卷积不同，尽管方差一致。

</div>

<div data-mb-solution="ch143-ex04-answer" data-mb-for="ch143-ex04">

**143.4 解。** $2X$ 的中心为四，方差为 $2^2\cdot3=12$。相加再平移给中心 $4-1-4=-1$，方差 $12+5=17$。由 R 变换唯一性是半圆分布 $\sigma_{-1,17}$，其严格支撑为 $[-1-2\sqrt{17},-1+2\sqrt{17}]$：半径由标准半圆的尺度变换得到，且该区间内部密度严格正。

</div>

<div data-mb-solution="ch143-ex05-answer" data-mb-for="ch143-ex05">

**143.5 解。** 对等式两侧取 R 芽，可消去 $R_\eta$，得 $R_\mu=R_\nu$，命题 143.4 保证 $\mu=\nu$。然而差不是任意可实现的 R 芽。例如 $R_{\delta_0}-R_{\sigma_{0,1}}=-w$ 对应一阶累积量为零，二阶为 $-1$，由二阶矩公式将要求实概率测度具有负方差，不可能。因此该交换幺半群有消去律却不能直接将所有 R 芽差解释为概率测度。

</div>

## 第一百四十四章

<div data-mb-solution="ch144-ex01-answer" data-mb-for="ch144-ex01">

**144.1 解。** 由 $m_n=q$，
$$
\kappa_1=q,\quad\kappa_2=q-q^2,\quad
\kappa_3=q-3\kappa_2q-q^3=q-3q^2+2q^3.
$$
四阶非交叉分拆公式给
$$
\kappa_4=q-4\kappa_3q-2\kappa_2^2-6\kappa_2q^2-q^4
=q-6q^2+10q^3-5q^4.
$$
$q^4$ 的系数为 $-8-2+6-1=-5$。

</div>

<div data-mb-solution="ch144-ex02-answer" data-mb-for="ch144-ex02">

**144.2 解。** 取 $q=\lambda/N$，由自由可加性，
$$
\kappa_1(X_N)=\lambda,\quad
\kappa_2(X_N)=\lambda-\lambda^2/N,\quad
\kappa_3(X_N)=\lambda-3\lambda^2/N+2\lambda^3/N^2.
$$
一阶累积量就是均值，二阶就是方差，三阶即中心化三阶矩。三者的极限均为 $\lambda$。

</div>

<div data-mb-solution="ch144-ex03-answer" data-mb-for="ch144-ex03">

**144.3 解。** 乘以 $1-zM(z)$ 后得到 $M=1+zM^2+(\lambda-1)zM$。故令 $m_0=1$，
$$
m_n=\sum_{i=0}^{n-1}m_im_{n-1-i}+(\lambda-1)m_{n-1}.
$$
当 $n=5$，给 $m_5=(1+\lambda)m_4+2m_1m_3+m_2^2$。将正文前四阶矩代入并合并同类项得
$$
m_5=\lambda+10\lambda^2+20\lambda^3+10\lambda^4+\lambda^5.
$$

</div>

<div data-mb-solution="ch144-ex04-answer" data-mb-for="ch144-ex04">

**144.4 解。** 取 $\nu_N=(1-1/N)\delta_0+N^{-1}\delta_N$，$N\ge1$。任意有界连续测试函数 $f$ 的积分为 $f(0)+[f(N)-f(0)]/N\to f(0)$，所以弱收敛。其一阶矩为 $N/N=1$，不收敛到零，二阶矩为 $N^2/N=N$，正好缺少统一高阶矩控制。如果二阶矩统一有界，尾部一阶积分可由统一上界除以截断阈值控制，弱收敛伴随该控制将使一阶矩趋零，这与本例矛盾。

</div>

<div data-mb-solution="ch144-ex05-answer" data-mb-for="ch144-ex05">

**144.5 解。** 按仿射尺度和自由加法，固定 $k$ 的累积量为
$$
a^kN\kappa_k(\lambda/N)+b^kN\kappa_k(\gamma/N)
\ \longrightarrow\ \lambda a^k+\gamma b^k,
$$
这里 $\kappa_k(q)$ 是期望为 $q$ 的投影累积量。极限 R 形式芽为 $\lambda a/(1-aw)+\gamma b/(1-bw)$（大小为零时此项为零）。已存在的自由 Poisson 分布经过实数尺度推前（允许负数、零）再自由卷积，即 $D_a\pi_\lambda\boxplus D_b\pi_\gamma$，正具有这些累积量。故其矩是逐阶极限的候选，且紧支撑，唯一由矩决定。这个候选的识别不需要预先假设任意累积量数列可由分布实现。

</div>

## 第一百四十五章

<div data-mb-solution="ch145-ex01-answer" data-mb-for="ch145-ex01">

**145.1 解。** $a+b=2(1+\lambda)$、$ab=(1-\lambda)^2$，故判别式相乘正确。因 $S(z)/z\to1$，以该分支展开
$$
S(z)=z-(1+\lambda)-2\lambda z^{-1}+O(z^{-2}).
$$
系数可由平方比较：常数项为 $-(1+\lambda)$，$z^0$ 项要求 $(1+\lambda)^2+2C=(1-\lambda)^2$，故 $C=-2\lambda$。代入 (145.1) 得 $G(z)=z^{-1}+\lambda z^{-2}+O(z^{-3})$，与总质量一、均值 $\lambda$ 一致。

</div>

<div data-mb-solution="ch145-ex02-answer" data-mb-for="ch145-ex02">

**145.2 解。** 当 $\lambda=1/4$，$a=1/4,b=9/4$，支撑 $\{0\}\cup[1/4,9/4]$，原子质量 $3/4$，连续质量 $1/4$。当 $\lambda=1$，支撑 $[0,4]$，原子零，连续质量一。当 $\lambda=4$，支撑 $[1,9]$，原子零，连续质量一。

</div>

<div data-mb-solution="ch145-ex03-answer" data-mb-for="ch145-ex03">

**145.3 解。** 强度一时，$f(x)=(2\pi)^{-1}\sqrt{(4-x)/x}$，以 $x=4\sin^2\theta$、$0<\theta<\pi/2$ 代换，得
$$
f(x)\,dx=\frac4\pi\cos^2\theta\,d\theta.
$$
故积分为 $(4/\pi)(\pi/4)=1$。一阶矩为 $(16/\pi)\int_0^{\pi/2}\sin^2\theta\cos^2\theta\,d\theta=(16/\pi)(\pi/16)=1$。

</div>

<div data-mb-solution="ch145-ex04-answer" data-mb-for="ch145-ex04">

**145.4 解。** $r=9/4$，$\sqrt r=3/2$，端点 $A_r=1/4,B_r=25/4$，零处原子质量 $1-1/r=5/9$，支撑 $\{0\}\cup[1/4,25/4]$。由 $R(w)=1/(1-rw)$，一阶累积量一、二阶累积量 $9/4$，所以均值一、方差 $9/4$。

</div>

<div data-mb-solution="ch145-ex05-answer" data-mb-for="ch145-ex05">

**145.5 解。** 当 $\lambda>0,\lambda\ne1$，$a>0$，所以在 $x\downarrow a$ 有
$$
f(x)\sim \frac{\sqrt{b-a}}{2\pi a}\sqrt{x-a};
$$
而 $x\uparrow b$ 有
$$
f(x)\sim \frac{\sqrt{b-a}}{2\pi b}\sqrt{b-x}.
$$
这是将其余连续非零因子直接代入端点得到。强度一时 $a=0$，分母 $x$ 同时趋零，必须保留它和分子中的 $\sqrt{x}$ 的比，给左端 $1/(\pi\sqrt{x})$ 的可积发散，而不是平方根趋零。

</div>

## 第一百四十六章

<div data-mb-solution="ch146-ex01-answer" data-mb-for="ch146-ex01">

**146.1 解。** 位置 $1$ 消去，$2$ 消去，$3$ 创建，$4$ 保持，$5$ 标量，$6$ 创建。从右至左执行：创建 $f$，乘 $c$，使 $f$ 变为 $Tf$，创建 $f$ 到栈顶得 $f\otimes Tf$，消去该顶层贡献 $\langle f,f\rangle$ 并恢复 $Tf$，最后消去贡献 $\langle f,Tf\rangle$，得到
$$
c\|f\|^2\langle f,Tf\rangle\Omega.
$$
真空矩贡献为其标量系数。

</div>

<div data-mb-solution="ch146-ex02-answer" data-mb-for="ch146-ex02">

**146.2 解。** $\kappa_k=2(-1)^k+3\cdot2^k$，所以
$$
\kappa_1=4,\quad\kappa_2=14,\quad\kappa_3=22,\quad\kappa_4=50.
$$
均值四、方差十四。R 芽为 $-2/(1+w)+6/(1-2w)$。

</div>

<div data-mb-solution="ch146-ex03-answer" data-mb-for="ch146-ex03">

**146.3 解。** 对 $k\ge2$ 有 $\kappa_k=2^{k-2}+4(-3)^{k-2}$。故 $\kappa_2=5,\kappa_3=-10,\kappa_4=40$，并且
$$
R(w)=\frac{w}{1-2w}+\frac{4w}{1+3w}.
$$
三阶累积量为负，因为 $T$ 可有负谱；自伴的实分布并不要求所有奇阶累积量非负。

</div>

<div data-mb-solution="ch146-ex04-answer" data-mb-for="ch146-ex04">

**146.4 解。** $\kappa_k=\frac12\int_{-1}^1 t^k\,dt$，故 $\kappa_1=0,\kappa_2=1/3,\kappa_3=0,\kappa_4=1/5$。第四阶矩 $m_4=\kappa_4+2\kappa_2^2=1/5+2/9=19/45$。模型中 $c=0,\|f\|^2=1/3,\|T\|=1$，所以分布支撑在 $[-1-2/\sqrt3,1+2/\sqrt3]$ 内，未主张该界精确。

</div>

<div data-mb-solution="ch146-ex05-answer" data-mb-for="ch146-ex05">

**146.5 解。** Fock 公式给
$$
R_X(w)=m+\lambda t+vw+\frac{\lambda t^2w}{1-tw}
=m+vw+\frac{\lambda t}{1-tw}.
$$
这是 $\sigma_{m,v}\boxplus D_t\pi_\lambda$ 的 R 芽。因此由紧支撑唯一性，$X$ 正具有该分布。这包括 $t=0$ 或 $\lambda=0$ 时自由 Poisson 项变为零点质量，以及 $v=0$ 时半圆退化为 $\delta_m$。

</div>

## 第一百四十七章

<div data-mb-solution="ch147-ex01-answer" data-mb-for="ch147-ex01">

**147.1 解。** 中心化不会改变二阶及更高累积量。中心化矩关系给 $\kappa_2=v,\kappa_3=m_3,\kappa_4=m_4-2v^2$。Hankel 条件的二阶主子矩阵非负，因此行列式 $v(m_4-2v^2)-m_3^2\ge0$，除以 $v>0$ 即得所述不等式。

</div>

<div data-mb-solution="ch147-ex02-answer" data-mb-for="ch147-ex02">

**147.2 解。** 条件 Hankel 非负给 $\kappa_2\kappa_{2j}\ge|\kappa_{j+1}|^2$，来自指标 $1,j$ 的 $2\times2$ 主矩阵。由于 $\kappa_2=0$，每个 $j\ge2$ 都有 $\kappa_{j+1}=0$。连同 $\kappa_2=0$ 即所有高阶皆零。R 芽只有常数 $\kappa_1$，由递归唯一性其紧支撑实概率测度为 $\delta_{\kappa_1}$。

</div>

<div data-mb-solution="ch147-ex03-answer" data-mb-for="ch147-ex03">

**147.3 解。** 标准正态测度 $\gamma$ 的矩满足 $\sum\bar a_i a_j s_{i+j}=\int|\sum a_it^i|^2d\gamma(t)\ge0$。对任意有限 $R\ge0$，选 $T>R$。$\gamma(\{|t|\ge T\})$ 为某个正数 $d$，故 $s_{2n}\ge d T^{2n}$。若有界 $s_k\le CR^k$，将两式比较并让 $n\to\infty$ 矛盾。若存在有界自伴 $T_0$ 和向量 $f$ 实现全部矩，则 $|s_k|\le\|f\|^2\|T_0\|^k$，也矛盾。因此非负 Hankel 矩阵本身不保证有界表示。

</div>

<div data-mb-solution="ch147-ex04-answer" data-mb-for="ch147-ex04">

**147.4 解。** $R_\mu(w)=3+2w+4w/(1-2w)=1+2w+2/(1-2w)$，故
$$
R_{\mu_u}(w)=u+\ 2uw+\frac{2u}{1-2w}.
$$
均值 $3u$，方差 $6u$，第三阶累积量 $8u$。由 R 芽相加，$\mu_u=\delta_u\boxplus\sigma_{0,2u}\boxplus D_2\pi_u$。$u=0$ 时三项均退化为零点质量。

</div>

<div data-mb-solution="ch147-ex05-answer" data-mb-for="ch147-ex05">

**147.5 解。** 在 (147.6) 中有 $\int1\,d\rho=\kappa_2=v>0$、$\int t\,d\rho=\kappa_3$、$\int t^2\,d\rho=\kappa_4$。令 $t_0=\kappa_3/v$，则
$$
\int(t-t_0)^2\,d\rho=\kappa_4-\kappa_3^2/v=0.
$$
非负积分为零，故 $\rho=v\delta_{t_0}$。若 $t_0=0$，R 芽为 $\kappa_1+vw$，即 $\sigma_{\kappa_1,v}$。若 $t_0\ne0$，令 $\lambda=v/t_0^2>0$，则
$$
R_\mu(w)=\kappa_1+\frac{vw}{1-t_0w}
=(\kappa_1-\lambda t_0)+\frac{\lambda t_0}{1-t_0w}.
$$
故分布为 $\delta_{\kappa_1-\lambda t_0}\boxplus D_{t_0}\pi_\lambda$（尺度可为负），由 R 芽唯一性证明。

</div>

## 第一百四十八章

<div data-mb-solution="ch148-ex01-answer" data-mb-for="ch148-ex01">

**148.1 解。** 唯一弦为 $a_1a_3$，将 $b_1,b_2$ 与 $b_3,b_4$ 分开。因此 $K(\pi)=\{\{b_1,b_2\},\{b_3,b_4\}\}$，两块各自允许整块或两单点，故有 $2\cdot2=4$ 个相容分拆。块数也等于 $4+1-3=2$。

</div>

<div data-mb-solution="ch148-ex02-answer" data-mb-for="ch148-ex02">

**148.2 解。** 若 $\pi$ 为单块，弦连接相继 $a_i$，共 $n-1$ 条，切出 $n$ 个区域，每个含一个 $b_i$，故 $K(\pi)$ 全单点，相容分拆唯一，块数 $n=n+1-1$。若 $\pi$ 全单点，圆盘无弦，$K(\pi)$ 为全体 $b$ 的单块，所有 $NC(n)$ 分拆均相容，按命题 144.3 共 $C_n$ 个，块数 $1=n+1-n$。

</div>

<div data-mb-solution="ch148-ex03-answer" data-mb-for="ch148-ex03">

**148.3 解。** 原迹由循环性给 $\tau(apbp)$。两个 $a,b$ 位置若成单块，$p$ 位置必须各为单点，贡献 $\kappa_2(a,b)t^2$；两个 $a,b$ 位置若均为单点，两个 $p$ 位置可以任意非交叉分拆，累积贡献之和为 $\tau(p^2)=t$，于是贡献 $\tau(a)\tau(b)t$。总和除以 $t$，得 $t\kappa_2(a,b)+\tau(a)\tau(b)=t\tau(ab)+(1-t)\tau(a)\tau(b)$。

</div>

<div data-mb-solution="ch148-ex04-answer" data-mb-for="ch148-ex04">

**148.4 解。** 角 R 芽为 $tw$，故角分布为 $\sigma_{0,t}$，二阶矩为 $t$，四阶为 $2t^2$。原迹下 $(1-t)\delta_0+t\sigma_{0,t}$，因为互补角上 $y=0$；因此非零阶矩为角矩乘 $t$，二阶为 $t^2$、四阶为 $2t^3$。

</div>

<div data-mb-solution="ch148-ex05-answer" data-mb-for="ch148-ex05">

**148.5 解。** 取自由投影 $p,q$ 的迹均为 $1/2$，令 $B_i=\operatorname{span}(1,q)$、$y=pqp-p/2$。原变量 $q-1/2$ 为中心化取值 $\pm1/2$ 的 Bernoulli 变量，二、三、四阶累积量分别为 $1/4,0,-1/16$。自由压缩以 $t=1/2$ 缩放后，$y$ 在角迹下满足
$$
\tau_p(y)=0,\qquad \tau_p(y^2)=1/8,\qquad
\tau_p(y^3)=0,\qquad \tau_p(y^4)=-1/128+2(1/8)^2=3/128.
$$
若 $pB_ip=\operatorname{span}(p,y)$ 对乘法闭合，则 $y^2=\alpha p+\beta y$。先取角迹得 $\alpha=1/8$，再乘 $y$ 取迹得 $\beta=0$，随即 $\tau_p(y^4)=1/64$，矛盾。

对自由性，压缩公式 (148.3) 保证由单个压缩元素组成的所有混合标签累积量皆为零。现考虑每个参数都是某一标签的若干压缩元素的非空乘积，按这些参数的总因子数与参数数之差作归纳（为零时即单因子情形）。若某参数含两个以上因子，把它分解为两个相邻同标签的非空乘积参数。以 (142.2) 把原混合累积量写成拆后词中各分拆的累积量贡献，分拆必须是单块，或者恰有两个块且拆开的相邻参数分居两块。拆后词的总因子数不变、参数数增一，因而复杂度严格减一；其任意子块的复杂度至多为这个新复杂度。若为单块，仍混合，归纳给零；若为两块且两块均纯标签，则因拆开的两个参数同标签而分居两块，两块标签也相同，与原词混合矛盾，所以至少有一个混合子块，由归纳其累积量为零。故原累积量亦为零。最后，多线性扩展到这些乘积的线性组合，单位项由高阶单位消失性质处理，得到生成子代数之间的混合累积量皆零。由定理 142.5，这些子代数自由独立；若取其范数闭包，自由矩条件亦由连续性保持。
</div>

## 第一百四十九章

<div data-mb-solution="ch149-ex01-answer" data-mb-for="ch149-ex01">

**149.1 解。** 角均值 $s=2/3$、角方差 $ts(1-s)=2/27$，角二阶矩为 $s^2+ts(1-s)=4/9+2/27=14/27$。原迹的一、二阶矩由 (149.5) 分别乘 $t=1/3$，故为 $2/9,14/81$。

</div>

<div data-mb-solution="ch149-ex02-answer" data-mb-for="ch149-ex02">

**149.2 解。** $a=(1-\sqrt3)^2/8=(2-\sqrt3)/4$，$b=(1+\sqrt3)^2/8=(2+\sqrt3)/4$。角分布在零处质量 $(3/4-1/2)/(3/4)=1/3$，一处质量 $(3/4+1/2-1)/(3/4)=1/3$，连续质量 $1/3$。原迹在零处质量 $1-t+t/3=1/4+1/4=1/2$，一处质量 $t/3=1/4$。

</div>

<div data-mb-solution="ch149-ex03-answer" data-mb-for="ch149-ex03">

**149.3 解。** 代换 $x=\sin^2\theta$ 后 $f(x)\,dx=(2/\pi)\,d\theta$，其中 $0<\theta<\pi/2$，故总积分为一。一阶矩 $(2/\pi)\int_0^{\pi/2}\sin^2\theta\,d\theta=1/2$，二阶矩 $(2/\pi)\int_0^{\pi/2}\sin^4\theta\,d\theta=3/8$，方差 $3/8-1/4=1/8$。与角迹均值 $s=1/2$、方差 $ts(1-s)=1/8$ 一致。

</div>

<div data-mb-solution="ch149-ex04-answer" data-mb-for="ch149-ex04">

**149.4 解。** 由 $p^2=p,q^2=q$ 和迹性，对 $n\ge1$，
$$
\tau((pqp)^n)=\tau((pq)^n)=\tau((qp)^n)=\tau((qpq)^n).
$$
原迹均为概率测度且支撑在 $[0,1]$，故矩相同推出分布相同。也可从 (149.4)–(149.5) 看见端点 $a,b$ 对 $t,s$ 对称，连续原迹密度的 $t$ 因子消掉，原迹零原子为 $1-t+(t-s)_+=1-\min(t,s)$，一原子为 $(t+s-1)_+$，均对称。角谱分布的归一单位质量不同，均值分别为 $s,t$，当 $s\ne t$ 时显然不同。

</div>

<div data-mb-solution="ch149-ex05-answer" data-mb-for="ch149-ex05">

**149.5 解。** 在 Hilbert 空间表示中限制到 $pH$。若 $\xi=p\xi$ 且 $pqp\,\xi=\xi$，则
$$
\|(1-q)\xi\|^2=\langle\xi,(1-q)\xi\rangle
=\|\xi\|^2-\langle\xi,pqp\,\xi\rangle=0,
$$
故 $\xi\in pH\cap qH$；反过来显然是特征值一向量。若 $pqp\,\xi=0$，则 $\|q\xi\|^2=\langle\xi,pqp\,\xi\rangle=0$，所以 $\xi\in pH\cap(1-q)H$，反向亦显然。在 von Neumann 代数中交空间正交投影就是投影格的交，并且正规迹给谱测度的原子权重。因此
$$
\tau(p\wedge q)=(t+s-1)_+,\qquad
\tau(p\wedge(1-q))=(t-s)_+.
$$
这里使用的是角代数谱投影而非整个代数的零特征投影，因此计算第二个交投影时不额外计入 $1-p$。

</div>

## 第一百五十章

<div data-mb-solution="ch150-ex01-answer" data-mb-for="ch150-ex01">

**150.1 解。** $\psi(z)=mz+qz^2+O(z^3)$。设 $\chi(w)=Aw+Bw^2+O(w^3)$，组合 $\psi(\chi(w))=w$ 得 $mA=1$、$mB+qA^2=0$，故
$$
\chi(w)=\frac wm-\frac{q}{m^3}w^2+O(w^3),\qquad
S(w)=\frac1m+\left(\frac1m-\frac{q}{m^3}\right)w+O(w^2).
$$
所以 $S(0)=1/m$，$S'(0)=(m^2-q)/m^3$。对于均值一的实自伴变量，斜率恰是负方差。

</div>

<div data-mb-solution="ch150-ex02-answer" data-mb-for="ch150-ex02">

**150.2 解。** 置 $\alpha=1+w$、$c=(\alpha w)^{-1}$。左右乘后展开
$$
(1-ua)(1-vb)-c(-w+\alpha ua)(-w+\alpha vb).
$$
常数项 $1-cw^2=1-w/\alpha=1/\alpha$；$ua,vb$ 的系数均为 $-1+c\alpha w=0$；$uvab$ 系数为 $1-c\alpha^2=1-\alpha/w=-1/w$。故结果 $1/\alpha-uvab/w$。全程的乘法顺序都是先 $a$ 后 $b$，不出现交换 $ab$ 为 $ba$，因此非交换时仍有效。

</div>

<div data-mb-solution="ch150-ex03-answer" data-mb-for="ch150-ex03">

**150.3 解。** 由上一题 S 芽初项，两变量分别为 $1-v_xw+O(w^2)$、$1-v_yw+O(w^2)$。乘法公式给卷积 S 芽 $1-(v_x+v_y)w+O(w^2)$，因此均值一、方差 $v_x+v_y$。这里乘积有界但一般非自伴；自由卷积分布由正的对称乘积定义，并具有相同矩，所以可谈其实分布的方差。

</div>

<div data-mb-solution="ch150-ex04-answer" data-mb-for="ch150-ex04">

**150.4 解。** 投影的所有非零阶矩均为 $t$，所以 $\psi_p(z)=tz/(1-z)$，$\chi_p(w)=w/(t+w)$，故 $S_p(w)=(1+w)/(t+w)$。若 $t=0$，$\psi_p=0$，没有局部复合逆；上述表达式直接代 $t=0$ 会在原点有真极点，不能作为定义中的解析芽。

</div>

<div data-mb-solution="ch150-ex05-answer" data-mb-for="ch150-ex05">

**150.5 解。** 正非零测度的均值严格正且卷积均值为乘积，因此在 $\eta\ne\delta_0$ 时，一边为零测度恰当且仅当对应因子为零；这覆盖 $\mu$ 或 $\nu$ 为 $\delta_0$ 的情形。其余两者均非零，S 芽等式为 $S_\mu S_\eta=S_\nu S_\eta$。$S_\eta(0)=1/m_1(\eta)>0$，故在足够小邻域可除，得到 $S_\mu=S_\nu$，由局部逆和紧支撑矩唯一性得 $\mu=\nu$。若 $\eta=\delta_0$，所有卷积结果均为 $\delta_0$，取不同点质量即可反例。

</div>

## 第一百五十一章

<div data-mb-solution="ch151-ex01-answer" data-mb-for="ch151-ex01">

**151.1 解。** 用 (151.4)，$m=2$ 时 $b_n=(2n+1)^{-1}\binom{3n}{n}$，得到 $1,3,12,55,273$；$m=3$ 时 $b_n=(3n+1)^{-1}\binom{4n}{n}$，得到 $1,4,22,140,969$。两者 $b_1=1$，$b_2$ 分别为三、四，故方差为二、三，即 $m$。

</div>

<div data-mb-solution="ch151-ex02-answer" data-mb-for="ch151-ex02">

**151.2 解。** $S(w)=[(1+rw)(1+sw)]^{-1}$，所以 $\chi(w)=w/[(1+w)(1+rw)(1+sw)]$。取 $w=W(z)$ 并使用逆函数恒等式，得到题中的方程。由引理 151.2，$b_n=n^{-1}[u^{n-1}]((1+u)(1+ru)(1+su))^n$。将 $F(u)=1+Au+Bu^2+rs u^3$，其中 $A=1+r+s,B=r+s+rs$，代入前三阶：
$$
b_1=1,\qquad b_2=A,\qquad b_3=A^2+B
=(1+r+s)^2+r+s+rs.
$$
例如 $r=s=1$，得到 $b_2=3,b_3=12$。

</div>

<div data-mb-solution="ch151-ex03-answer" data-mb-for="ch151-ex03">

**151.3 解。** $b_n=(3n)!/[(2n+1)!n!]$，因此
$$
\frac{b_{n+1}}{b_n}=
\frac{(3n+1)(3n+2)(3n+3)}
{(n+1)(2n+2)(2n+3)}
\ \longrightarrow\ \frac{3^3}{2^2}=\frac{27}4.
$$
以对数平均取 $n$ 次根极限，再用引理 151.4，得到上端 $27/4$。

</div>

<div data-mb-solution="ch151-ex04-answer" data-mb-for="ch151-ex04">

**151.4 解。** 记 $C=\prod_{j=1}^m c_j>0$。各尺度因子的 S 芽为 $1/[c_j(1+w)]$，相乘给 $S(w)=1/[C(1+w)^m]$，恰是 $D_C\rho_m$ 的 S 芽。由唯一性即该尺度推前分布，$n$ 阶矩为
$$
C^n\frac1{mn+1}\binom{(m+1)n}{n}.
$$
尺度为正，支撑最小点仍零、最大点为 $CL_m$；原零点无原子，推前亦无零点原子。

</div>

<div data-mb-solution="ch151-ex05-answer" data-mb-for="ch151-ex05">

**151.5 解。** 写 $M_m(-r)=\varepsilon v_\varepsilon$，则 $v_\varepsilon^d+\varepsilon v_\varepsilon=1$。定理 151.6 已给 $v_\varepsilon\to1$。设 $F(v,\varepsilon)=v^d+\varepsilon v-1$，在 $(1,0)$ 处 $F=0$ 且 $\partial_vF=d\ne0$，由解析隐函数定理，存在唯一局部解析解 $v(\varepsilon)$，$v(0)=1$。对方程求导在零处得 $dv'(0)+1=0$，所以 $v(\varepsilon)=1-\varepsilon/d+O(\varepsilon^2)$。实际 $v_\varepsilon$ 趋一，故属于该唯一局部分支。乘以 $\varepsilon$ 就得到题设展开。

</div>

## 第一百五十二章

<div data-mb-solution="ch152-ex01-answer" data-mb-for="ch152-ex01">

**152.1 解。** 取 $p(t)=(t-1)(t+1)^2$，则 $p(1)=p(-1)=0$，故 $p(X)=0$。在非对角谱点对，差商为零；对角导数 $p'(1)=4,p'(-1)=0$，所以 $L_X(p)=4q^2>0$。共轭关系左侧为零，矛盾。

</div>

<div data-mb-solution="ch152-ex02-answer" data-mb-for="ch152-ex02">

**152.2 解。** $\partial(t^2)=1\otimes t+t\otimes1$，其双迹为 $2m$。$\partial(t^3)=1\otimes t^2+t\otimes t+t^2\otimes1$，双迹为 $2\tau(X^2)+m^2=2v+3m^2$。故共轭变量的两个内积分别为这两值。

</div>

<div data-mb-solution="ch152-ex03-answer" data-mb-for="ch152-ex03">

**152.3 解。** $\xi_X=X/v$，故内积等于 $\tau(X^6)/v=5v^3/v=5v^2$。另一方面差商的双迹为
$$
\tau(1)\tau(X^4)+\tau(X)\tau(X^3)+\tau(X^2)^2
+\tau(X^3)\tau(X)+\tau(X^4)\tau(1)
=2v^2+v^2+2v^2=5v^2,
$$
与显式共轭变量一致。

</div>

<div data-mb-solution="ch152-ex04-answer" data-mb-for="ch152-ex04">

**152.4 解。** 自由 Poisson 在 $\lambda\in(0,1)$ 时零点有质量 $1-\lambda>0$ 的原子；$\lambda=0$ 时为零处单位点质量。两种情形均由定理 152.4 排除有限 Fisher 信息。$\lambda=1$ 时该原子消失，但原子障碍只是必要条件，并非充分判据；要判定有限性还需证明共轭变量的平方可积表示，不能仅从无原子推断。

</div>

<div data-mb-solution="ch152-ex05-answer" data-mb-for="ch152-ex05">

**152.5 解。** 记 $Z=X-m1$。由 (152.3)，$\langle\xi_X,Z\rangle_2=1$，且 $\|Z\|_2^2=v$，所以
$$
\left\|\xi_X-\frac{Z}{v}\right\|_2^2
=\|\xi_X\|_2^2-\frac2v\operatorname{Re}\langle\xi_X,Z\rangle_2
+\frac1{v^2}\|Z\|_2^2
=\Phi^*(X)-\frac1v.
$$
该差为零恰当且仅当 $\xi_X=Z/v$，由定理 152.2 等价于相应中心、方差的半圆分布。

</div>

## 第一百五十三章

<div data-mb-solution="ch153-ex01-answer" data-mb-for="ch153-ex01">

**153.1 解。** 三次 $x$ 位置给
$$
\partial_xP=1\otimes yx^2+xy\otimes x+xyx\otimes1,\qquad
\partial_yP=x\otimes x^2.
$$
令 $m=\tau(X),v_2=\tau(X^2),b=\tau(Y)$。由自由性 $\tau(YX^2)=bv_2,\tau(XY)=mb$，并用迹得到 $\tau(XYX)=\tau(YX^2)=bv_2$。所以定理 153.3 给 $\langle\xi_X,XYX^2\rangle_2=2bv_2+m^2b$、$\langle\xi_Y,XYX^2\rangle_2=mv_2$。

</div>

<div data-mb-solution="ch153-ex02-answer" data-mb-for="ch153-ex02">

**153.2 解。** 三个词相对于 $x$ 的差商分别为 $0,1\otimes y,y\otimes y$，故双迹分别为 $0,\tau(Y),\tau(Y)^2$。由混合共轭定理这就是所求三个迹。若 $\tau(Y)=0$，三者全部为零。

</div>

<div data-mb-solution="ch153-ex03-answer" data-mb-for="ch153-ex03">

**153.3 解。** 代入 $\beta=1-\alpha$，配方得
$$
\alpha^2 A+(1-\alpha)^2 B
=(A+B)\left(\alpha-\frac B{A+B}\right)^2+\frac{AB}{A+B}.
$$
因此唯一最优为 $\alpha=B/(A+B),\beta=A/(A+B)$。$A=2,B=6$ 时最小值 $12/8=3/2$，由 (153.5) 为和的 Fisher 上界。

</div>

<div data-mb-solution="ch153-ex04-answer" data-mb-for="ch153-ex04">

**153.4 解。** $3X,-2Y$ 自由且仍为中心半圆，方差分别为 $9,16$。和 $Z=3X-2Y$ 为中心半圆方差 $25$。其共轭变量为 $Z/25$，Fisher 信息 $1/25$；各输入信息由尺度式为 $1/9,1/16$，倒数之和 $9+16=25$ 与和的信息倒数相等，故 Stam 等号成立。

</div>

<div data-mb-solution="ch153-ex05-answer" data-mb-for="ch153-ex05">

**153.5 解。** 将 $kN$ 个变量分为 $k$ 组，每组 $N$ 个，令 $W_j=N^{-1/2}\sum_{i=(j-1)N+1}^{jN}X_i$。各组生成的代数自由，且 $W_j$ 同分布于 $Z_N$（自由同分布的矩由共同累积量确定）。有 $Z_{kN}=k^{-1/2}\sum_{j=1}^kW_j$，对这些变量应用推论 153.6 的上界，得 $\Phi^*(Z_{kN})\le\Phi^*(Z_N)$。这比较的是倍数关系 $N\mid kN$，相邻 $N,N+1$（$N>1$）一般不满足此关系，所以不能由这里的分组论证推出全部相邻单调性。

</div>

## 第一百五十四章

<div data-mb-solution="ch154-ex01-answer" data-mb-for="ch154-ex01">

**154.1 解。** 对 $\tfrac12\log(u^2+\varepsilon^2)$ 求导即给 $u/(u^2+\varepsilon^2)$。在 (154.2) 中积分核对 $u$ 的导数为 $e^{-\varepsilon r}\sin(ru)$，绝对值不超过可积函数 $e^{-\varepsilon r}$，故可交换求导与积分。由指数积分取虚部得到
$$
\int_0^\infty e^{-\varepsilon r}\sin(ru)\,dr
=\operatorname{Im}(\varepsilon-iu)^{-1}=\frac{u}{\varepsilon^2+u^2}.
$$

</div>

<div data-mb-solution="ch154-ex02-answer" data-mb-for="ch154-ex02">

**154.2 解。** 因核为偶函数，
$$
E_\varepsilon(\eta,\eta)=2k_\varepsilon(0)-2k_\varepsilon(a-b)
=2\log\varepsilon-\log((a-b)^2+\varepsilon^2)<0.
$$
当 $\varepsilon\downarrow0$ 时趋向负无穷。这里 $\delta_a$ 和 $\delta_b$ 各自对数能量均为负无穷，不满足定理 154.4 对有限能量的假设，因而不能把这个极限当成该定理中的有限实二次型。

</div>

<div data-mb-solution="ch154-ex03-answer" data-mb-for="ch154-ex03">

**154.3 解。** 定理 154.4 给 $A+B-2E(\mu,\nu)\le0$，移项即得 $E(\mu,\nu)\ge(A+B)/2$。由该定理的严格负定性，等号当且仅当 $\mu-\nu=0$，即两测度相同。

</div>

<div data-mb-solution="ch154-ex04-answer" data-mb-for="ch154-ex04">

**154.4 解。** 中心零均匀分布在区间 $[-h,h]$ 上，方差为 $(2h)^{-1}\int_{-h}^h x^2\,dx=h^2/3$，所以 $h=\sqrt{3v}$。区间长度 $2\sqrt{3v}$，从 $[0,1]$ 均匀分布推前的尺度为此值。因此对数能量
$$
\log(2\sqrt{3v})-\frac32=\frac12\log(12v)-\frac32.
$$

</div>

<div data-mb-solution="ch154-ex05-answer" data-mb-for="ch154-ex05">

**154.5 解。** 对任意两个不同的紧支撑有限能量测度和 $0<\theta<1$，其凸混合仍紧支撑、能量有限；$E$ 严格凹，而 $\int V\,d\mu$ 对测度线性且在紧支撑上有限。因此 $J_V$ 严格凹。如果某个凸约束集合存在两个不同且均取有限最大值的测度，那么其内部凸混合仍在约束集合中，且 $J_V$ 严格大于原最大值，矛盾。唯一性不自动保证最大化测度存在。

</div>

## 第一百五十五章

<div data-mb-solution="ch155-ex01-answer" data-mb-for="ch155-ex01">

**155.1 解。** 记 $D=\sqrt{x^2-4}>0$，则 $D'=x/D$。第一项导数为 $(2x-D-x^2/D)/4$，第二项导数 $(1+x/D)/(x+D)=1/D$，合并为
$$
\frac x2-\frac14D-\frac{x^2-4}{4D}
=\frac x2-\frac D2.
$$
即所求。

</div>

<div data-mb-solution="ch155-ex02-answer" data-mb-for="ch155-ex02">

**155.2 解。** $\sigma_{m,v}$ 是经 $t\mapsto m+\sqrt v\,t$ 的标准半圆推前，故
$$
U_{m,v}(x)=\frac12\log v+U\left(\frac{x-m}{\sqrt v}\right).
$$
在支撑 $[m-2\sqrt v,m+2\sqrt v]$ 上由标准势公式得
$$
U_{m,v}(x)=\frac12\log v+\frac{(x-m)^2}{4v}-\frac12.
$$
在其余实点严格小于该二次表达。

</div>

<div data-mb-solution="ch155-ex03-answer" data-mb-for="ch155-ex03">

**155.3 解。** 同方差均匀能量由练习 154.4 为 $\tfrac12\log(12v)-\tfrac32$；半圆能量由 (155.5) 等号为 $\tfrac12\log v-\tfrac14$，差值
$$
\frac54-\frac12\log12.
$$
它不依赖中心和方差，并由推论 155.5 的严格式为正，因为两测度的密度形状不同、不可能相同。也可用 $e^{5/2}>12$ 验证：指数级数截取 $0$ 到 $7$ 阶之和已大于十二。

</div>

<div data-mb-solution="ch155-ex04-answer" data-mb-for="ch155-ex04">

**155.4 解。** 置 $a=(2c)^{-1/2}>0$，令 $\nu$ 为 $\mu$ 在 $x\mapsto(x-m)/a$ 下的推前。则 $E(\mu)=E(\nu)+\log a$，且 $c\int(x-m)^2 d\mu=ca^2\int y^2 d\nu=\frac12\int y^2 d\nu$。所以
$$
J_{m,c}(\mu)=J(\nu)+\log a\le-\frac34-\frac12\log(2c).
$$
由定理 155.6，唯一等号是 $\nu=\sigma$，即 $\mu=\sigma_{m,1/(2c)}$，给所述最大值。

</div>

<div data-mb-solution="ch155-ex05-answer" data-mb-for="ch155-ex05">

**155.5 解。** 在 $[-2,2]$ 上 (155.3) 等号成立，故 (155.6) 第一项为零。因 $\mu,\sigma$ 的二阶矩都是一，$J(\sigma)-J(\mu)=E(\sigma)-E(\mu)=-1/4-E(\mu)$，得要求恒等式。若左侧为零，则非负积分为零；由 Fourier 变换连续性它们在全部正轴相等，再由实测度共轭及零点总质量在全实轴相等。紧支撑下逐阶微分得全部矩相同，再由多项式一致逼近，推出 $\mu=\sigma$。

</div>

## 第一百五十六章

<div data-mb-solution="ch156-ex01-answer" data-mb-for="ch156-ex01">

**156.1 解。** 协方差由 (156.1) 为 $\min(2,5)=2$。$S_5-2S_2=(S_5-S_2)-S_2$，后两个变量自由独立、方差分别三与二，故线性和为中心零方差五的半圆变量，其算子范数为 $2\sqrt5$（也可直接看对应实指标函数在两个不相交区间分别为 $-1,1$）。

</div>

<div data-mb-solution="ch156-ex02-answer" data-mb-for="ch156-ex02">

**156.2 解。** 等距时每个 $h_i=T/n$，由 (156.2) 得误差平方范数 $n(T/n)^2=T^2/n$，故范数 $T/\sqrt n$。对任意恰有 $n$ 个子区间的分割，由 Cauchy–Schwarz，
$$
\sum_i h_i^2\ge(\sum_i h_i)^2/n=T^2/n,
$$
等号当且仅当所有 $h_i$ 相等，因此等距最小。

</div>

<div data-mb-solution="ch156-ex03-answer" data-mb-for="ch156-ex03">

**156.3 解。** 写 $A=S_s,D=S_t-S_s$，$h=t-s$，展开 $(A+D)^3$。含一次 $D$ 的三项条件期望均零；$E_s(AD^2)=E_s(D^2 A)=hA$。对于夹心 $DAD$，任意 $B\in\mathcal M_s$，将 $A,B$ 中心化后展开 $\tau(BDAD)$，只有两个标量项贡献 $h\tau(B)\tau(A)$，因为交替中心化四词为零、单个中心化过去因子可循环后由自由性消失。因此 $E_s(DAD)=h\tau(A)1=0$（$\tau(S_s)=0$）。$E_s(D^3)=\tau(D^3)1=0$，所以 $E_s(S_t^3)=S_s^3+2hS_s$。

</div>

<div data-mb-solution="ch156-ex04-answer" data-mb-for="ch156-ex04">

**156.4 解。** $A,B$ 都中心化且自由，故交替中心化词 $ABAB$ 迹为零。对 $ABBA$，利用迹性等于 $\tau(A^2B^2)=\tau(A^2)\tau(B^2)=s(t-s)$（自由两个元素的二阶矩分解）。当 $0<s<t$ 时该乘积严格正，因此两种次序的四阶矩不同。

</div>

<div data-mb-solution="ch156-ex05-answer" data-mb-for="ch156-ex05">

**156.5 解。** 由半圆的自由加法，$X+S_t$ 仍为中心零、方差 $v+t$ 的半圆，故 Fisher 信息 $1/(v+t)$. 这小于 $1/t$，而第二个界倒数为 $v+t$，恰取得等号。

</div>

## 第一百五十七章

<div data-mb-solution="ch157-ex01-answer" data-mb-for="ch157-ex01">

**157.1 解。** 记 $D=S_t-S_s,h=t-s$。引理 157.1 给 $E_s(DS_sD)=h\tau(S_s)1=0$。同理 $\tau(S_s^2 D S_s^2 D)=h\tau(S_s^2)^2=hs^2$。

</div>

<div data-mb-solution="ch157-ex02-answer" data-mb-for="ch157-ex02">

**157.2 解。** $I(g)=s(g)$、$I(h)=s(h)=S_2$，均中心化半圆。各自方差为 $\int g^2=1+4=5$、$\int h^2=2$。协方差 $\tau(I(g)I(h))=\int gh=1+2=3$，并非自由独立，因为该值非零。

</div>

<div data-mb-solution="ch157-ex03-answer" data-mb-for="ch157-ex03">

**157.3 解。** 令 $A=S_s,Q=S_t-S_s,h=t-s$。双张量范数平方
$$
\|A\otimes1+1\otimes A\|_{\otimes_2}^2
=2\tau(A^2)+2|\tau(A)|^2=2s.
$$
等距得到随机积分 $AQ+QA$ 的平方范数为 $2sh$。直接看交叉项 $\langle AQ,QA\rangle_2=\tau(QAQA)=h\tau(A)^2=0$（夹心迹且 $\tau(A)=0$），各自平方范数均为 $hs$，验证相同值。

</div>

<div data-mb-solution="ch157-ex04-answer" data-mb-for="ch157-ex04">

**157.4 解。** 单区间积分为 $cA(S_t-S_s)B$，由等距，
$$
\|cA(S_t-S_s)B\|_2^2=|c|^2(t-s)\tau(A^*A)\tau(B^*B).
$$
内积中的伴随已自动处理复系数和非自伴因子，证明夹心公式及等距时没有要求过去元素自伴，因此此公式一般成立。

</div>

<div data-mb-solution="ch157-ex05-answer" data-mb-for="ch157-ex05">

**157.5 解。** 对分割 $0=t_0<\cdots<t_n=T$，取 $U_r^{\mathcal P}=S_{t_k}\otimes1$ 于 $(t_k,t_{k+1}]$，显然适应。对 $r$ 在对应子区间内，
$$
\|S_r\otimes1-S_{t_k}\otimes1\|_{\otimes_2}^2
=\|S_r-S_{t_k}\|_2^2=r-t_k.
$$
故与目标连续过程的平方范数差为 $\tfrac12\sum_k(t_{k+1}-t_k)^2\le T|\mathcal P|/2\to0$。这说明任意细分近似皆 Cauchy 且确定同一完备化元素。其平方范数为 $\int_0^T\tau(S_r^2)\,dr=\int_0^T r\,dr=T^2/2$，由等距，积分平方范数也为 $T^2/2$。

</div>

## 第一百五十八章

<div data-mb-solution="ch158-ex01-answer" data-mb-for="ch158-ex01">

**158.1 解。** 自由 Brownian 增量 $\|Q\|^2=4h$。由统一范数界，
$$
\|AQBQC\|_2\le4h,\qquad\|h\tau(B)AC\|_2\le h,
$$
三角不等式给总误差最多 $5h$。每个误差的过去条件期望为零，由引理 157.1 的夹心条件迹及双模性。较早误差属于较晚时间步的过去代数，所以保迹条件期望将二者的内积化为较早误差与较晚误差零条件期望的内积，故正交。

</div>

<div data-mb-solution="ch158-ex02-answer" data-mb-for="ch158-ex02">

**158.2 解。** 二阶 Itô 公式给左侧等于 $S_T^2-T1$。右侧由半圆二、四阶矩得平方范数 $2T^2-2T^2+T^2=T^2$。另一方面，$\tau(S_t)=0$，两个张量 $S_t\otimes1,1\otimes S_t$ 正交，平方范数各为 $t$。Itô 等距给左侧平方范数 $\int_0^T2t\,dt=T^2$，一致。

</div>

<div data-mb-solution="ch158-ex03-answer" data-mb-for="ch158-ex03">

**158.3 解。** 对 $i+j+k=3$，按固定 $j=0,1,2,3$ 分类，有 $4-j$ 个 $i,k$ 对，故
$$
V_5=4Z_t^3+3m_1Z_t^2+2m_2 Z_t+m_3 1.
$$
取迹得 $m_5'=4m_3+3m_1m_2+2m_2m_1+m_3=5m_3+5m_1m_2$。

</div>

<div data-mb-solution="ch158-ex04-answer" data-mb-for="ch158-ex04">

**158.4 解。** $m_1(0)=0$ 故恒零，$m_2(t)=v+t$。从 $n=4$ 的矩演化，
$$
m_4'(t)=3m_2(t)+2m_1(t)^2+m_2(t)=4(v+t),
$$
所以 $m_4(t)=a_4+4vt+2t^2$。在初值为中心半圆时 $a_4=2v^2$，结果为 $2(v+t)^2$，同半圆自由加法一致。

</div>

<div data-mb-solution="ch158-ex05-answer" data-mb-for="ch158-ex05">

**158.5 解。** 每个时间步恰含 $m$ 个增量的有序展开字词有 $\binom nm$ 个，每个范数至多 $K^{n-m}(2\sqrt{h_\ell})^m$。由于 $m\ge3$ 且 $h_\ell\le1$，有 $h_\ell^{m/2}\le h_\ell^{3/2}\le h_\ell|\mathcal P|^{1/2}$。对 $m=3,\ldots,n$、再对 $\ell$ 求和，利用 $\sum_\ell h_\ell=T$，得到题中上界，随网格宽度趋零。

</div>

## 第一百五十九章

<div data-mb-solution="ch159-ex01-answer" data-mb-for="ch159-ex01">

**159.1 解。** $-G\partial_zG$ 的前几项是
$$
z^{-3}+3m_1 z^{-4}+(4m_2+2m_1^2)z^{-5}+O(z^{-6}).
$$
而 $\partial_tG=m_1'z^{-2}+m_2'z^{-3}+m_3'z^{-4}+m_4'z^{-5}+\cdots$。比较系数得 $m_1'=0,m_2'=1,m_3'=3m_1,m_4'=4m_2+2m_1^2$，与 (158.3) 完全一致。

</div>

<div data-mb-solution="ch159-ex02-answer" data-mb-for="ch159-ex02">

**159.2 解。** 自伴预解的范数至多 $(\operatorname{Im}z)^{-1}$，预解恒等式给两个预解之差的范数至多 $\|Z_t-Z_s\|/(\operatorname{Im}z)^2$。这里 $\|Z_t-Z_s\|=2\sqrt{|t-s|}$，取归一迹不增加范数，就得到所述估计。它只给时间上的半 Hölder 连续性，除以 $|t-s|$ 后右侧随两时刻靠近而发散，不能单独推出时间导数存在；需定理 159.2 的矩积分方程解析延拓。

</div>

<div data-mb-solution="ch159-ex03-answer" data-mb-for="ch159-ex03">

**159.3 解。** 设 $b_j=-\operatorname{Im}w_j>0$、$y=\operatorname{Im}z>0$。方程给 $b_j=(y+tb_j)I_j$，故 $tI_j=tb_j/(y+tb_j)<1$。若 $w_1\ne w_2$，两个 Cauchy 核相减并消去差值，得到
$$
1=\left|t\int\frac{d\mu_0(x)}{(u_1-x)(u_2-x)}\right|
\le t\sqrt{I_1I_2}<1,
$$
矛盾。故负虚部解最多一个。

</div>

<div data-mb-solution="ch159-ex04-answer" data-mb-for="ch159-ex04">

**159.4 解。** 初值 Cauchy 变换为 $G_0(u)=u/(u^2-1)$，所求满足
$$
w=\frac{z-tw}{(z-tw)^2-1}.
$$
分母在 $u=z-tw\in\mathbb H$ 时非零。整理得
$$
t^2w^3-2tz w^2+(z^2-1+t)w-z=0.
$$
实际 Cauchy 变换为满足 $\operatorname{Im}w<0$ 的解，此时由定理 159.4 存在且唯一；不能任取三次方程根。$t=0$ 时退化为初值的线性方程，仍满足相同原则。

</div>

<div data-mb-solution="ch159-ex05-answer" data-mb-for="ch159-ex05">

**159.5 解。** R 芽满足 $R_{\mu_{s+t}}=R_{\mu_0}+(s+t)w=(R_{\mu_0}+sw)+tw$，由自由加法唯一性 $\mu_{s+t}=\mu_s\boxplus\sigma_{0,t}$。一阶累积量保持为初值均值 $m$；二阶累积量从初值方差 $v$ 增至 $v+t$。若 $v=0$，初值测度必为 $\delta_m$，自由加法卷积仅平移，故正时刻分布为 $\sigma_{m,t}$。

</div>

## 第一百六十章

<div data-mb-solution="ch160-ex01-answer" data-mb-for="ch160-ex01">

**160.1 解。** $\delta_a\boxplus\sigma_{0,t}=\sigma_{a,t}$，密度为 $(2\pi t)^{-1}\sqrt{4t-(x-a)^2}$ 在支撑内部的值。中心处等于 $1/(\pi\sqrt t)$，且密度连续。任取严格更小的常数，在中心附近正长度区间内密度都超过该较小常数，所以即使允许零测集合例外，也无法统一改善界。

</div>

<div data-mb-solution="ch160-ex02-answer" data-mb-for="ch160-ex02">

**160.2 解。** $I(a,v)=1/(a^2+v^2)$，因此 $\Omega_t=(-\sqrt t,\sqrt t)$，正解 $v_t(a)=\sqrt{t-a^2}$。在正集合上 $G_\mu(a+iv)=1/(a+iv)=(a-iv)/t$，所以 $\psi_t(a)=a+t(a-iv)/t+iv=2a$。相应密度 $f_t(x)=\sqrt{t-x^2/4}/(\pi t)=\sqrt{4t-x^2}/(2\pi t)$，$|x|<2\sqrt t$。此已经给出整个半圆连续部分并积分为一，故其他区间无测度。

</div>

<div data-mb-solution="ch160-ex03-answer" data-mb-for="ch160-ex03">

**160.3 解。** 记 $v=v_t(a)>0$、$D=(a-x)^2+v^2$。以隐函数法则，
$$
v_t'(a)=-\frac{\partial_a I}{\partial_v I}
=-\frac{\int(a-x)D^{-2}d\mu(x)}
{v\int D^{-2}d\mu(x)}.
$$
设 $F_t'(u)=A+iB$，实边界约束的微分给 $0=B+A v_t'$，故参数图实导数为 $A-Bv_t'=A+B^2/A$。必须先证明 $A>0$ 才能保证该实数严格正；单有 $|F_t'|>0$ 只足以推出复解析局部可逆，并不能确定实参数方向是否严格递增。

</div>

<div data-mb-solution="ch160-ex04-answer" data-mb-for="ch160-ex04">

**160.4 解。** 由定理 160.2，$\mu_t$ 受 $(\pi\sqrt t)^{-1}$ 倍 Lebesgue 测度支配，故任意 Lebesgue 零测 Borel 集亦为 $\mu_t$ 零测集。长度 $\ell$ 的区间最多含质量 $\ell/(\pi\sqrt t)$，同时总质量一，故统一界为 $\min(1,\ell/(\pi\sqrt t))$。区间端点无原子，不影响结果。

</div>

<div data-mb-solution="ch160-ex05-answer" data-mb-for="ch160-ex05">

**160.5 解。** $I(0,v)=1/(c^2+v^2)$，故 $v_t(0)>0$ 当且仅当 $t>c^2$，此时 $v_t(0)=\sqrt{t-c^2}$。对称性使 $G_\mu(iv)$ 纯虚，且由正参数条件 $\operatorname{Im}F_t(iv)=0$，因此 $\psi_t(0)=0$。密度公式给零处连续密度为 $\sqrt{t-c^2}/(\pi t)$。当 $t\le c^2$ 时，正参数局部公式不能直接用于零处。

</div>

## 第一百六十一章

<div data-mb-solution="ch161-ex01-answer" data-mb-for="ch161-ex01">

**161.1 解。** 当 $|a-c|<\sqrt t$，$v_t(a)=\sqrt{t-(a-c)^2}$；其他情形 $v_t(a)=0$。由 (161.1)，正参数区间内 $\psi_t(a)=a+(a-c)=2a-c$；外部 $\psi_t(a)=a+t/(a-c)$，在边界 $|a-c|=\sqrt t$ 时两公式一致。内导数二，外部严格区间导数 $1-t/(a-c)^2>0$，故全局严格递增。正集合端点像为 $c\pm2\sqrt t$，因而支撑为 $[c-2\sqrt t,c+2\sqrt t]$，与平移半圆吻合。

</div>

<div data-mb-solution="ch161-ex02-answer" data-mb-for="ch161-ex02">

**161.2 解。** 非原子实点乘以公共分母后，
$$
\prod_{j=1}^m(a-a_j)^2-t\sum_{j=1}^m p_j\prod_{k\ne j}(a-a_k)^2=0.
$$
该多项式次数恰为 $2m$，首项系数一，因为第二项次数至多 $2m-2$，故不同实根至多 $2m$。$\Omega_t$ 为有界开集，其分量端点均为这些根。不同分量可能在某个临界点相接（两个分量共用一个端点），所以单凭不同根数只能立即推出分量数至多 $2m-1$。进一步计代数重数：从负集合跨到正集合或反向须根的奇重数，共用端点而两侧均为正集合须根的偶重数至少二。因此每个分量的两个端点各耗费一个根重数，$2m$ 总重数限制给分量数至多 $m$。也可注意该多项式在非根处符号决定正集合：公共分母非负，正集合对应多项式负值，且在原子点该多项式严格负；从实轴两端的正值出发，以上重数计数立即成立。

</div>

<div data-mb-solution="ch161-ex03-answer" data-mb-for="ch161-ex03">

**161.3 解。** $t=1$ 时 $r_+=(3+\sqrt9)/2=3$、$r_-=0$。故 $B_1=2\cdot3^{3/2}/4=3\sqrt3/2$，支撑为 $[-3\sqrt3/2,3\sqrt3/2]$。中心密度连续代表元为零，但零的任意邻域内存在正密度区间的一部分，所以零仍属于支撑；两个闭谱区间在这一点相接。

</div>

<div data-mb-solution="ch161-ex04-answer" data-mb-for="ch161-ex04">

**161.4 解。** 初值尺度 $c=3$，标准化时间 $u=t/9$，故临界时间为九。$t=10>9$ 时，可直接用练习 160.5，中心密度为 $\sqrt{10-9}/(10\pi)=1/(10\pi)$。也可将标准时间 $10/9$ 的中心密度除以三，得到同值。

</div>

<div data-mb-solution="ch161-ex05-answer" data-mb-for="ch161-ex05">

**161.5 解。** 两根的乘积为 $r_+r_-=1-t$，而 $t\uparrow1$ 时 $r_+(t)\to3$，所以 $r_-(t)=(1-t)/r_+(t)\sim(1-t)/3$。再代入
$$
A_t=\frac{2r_-(t)^{3/2}}{1+r_-(t)}
$$
并用 $1+r_-(t)\to1$，得到所述 $3/2$ 次幂关闭速率。

</div>

## 第一百六十二章

<div data-mb-solution="ch162-ex01-answer" data-mb-for="ch162-ex01">

**162.1 解。** 对任意 $x\in M$，作为 $L^2$ 向量作用，有
$$
x=1(x)=\sum_i v_i e_N(v_i^*x)=\sum_i v_i E(v_i^*x).
$$
右边与左边均在原代数 $M$ 中，忠实迹使 $L^2$ 等式等价于代数等式，所以满足重建条件。

</div>

<div data-mb-solution="ch162-ex02-answer" data-mb-for="ch162-ex02">

**162.2 解。** 对每个原指标 $i$，新拟基中的 $k$ 个相同元素贡献
$$
k\cdot\frac{v_i}{\sqrt k}E\left(\frac{v_i^*x}{\sqrt k}\right)
=v_iE(v_i^*x),
$$
故重建不变。指数元每组的贡献为 $k(v_iv_i^*/k)=v_iv_i^*$，不变。拟基长度却增加 $k$ 倍，说明一般过完备拟基长度并非指数；只有附加正交单位 Gram 等条件时，才直接等于归一迹指数。

</div>

<div data-mb-solution="ch162-ex03-answer" data-mb-for="ch162-ex03">

**162.3 解。** Gram 投影 $P=I_r$，所以 (162.4) 给 $M_1\cong M_r(N)$。未归一迹取对角项和，$\operatorname{Tr}_1(1)=r$。若 $M$ 为因子，指数元为标量 $d1$，且 $d=\operatorname{Tr}_1(1)=r$，归一 Jones 投影迹为 $1/r$。

</div>

<div data-mb-solution="ch162-ex04-answer" data-mb-for="ch162-ex04">

**162.4 解。** 由新拟基重建每个旧 $v_i$，
$$
\sum_i v_iv_i^*=\sum_{i,j}w_jE(w_j^*v_i)v_i^*
=\sum_j w_j w_j^*,
$$
第二式正是旧拟基的伴随重建 (162.3) 应用于 $w_j^*$。因迹循环性，其迹为 $\sum_i\tau(v_i^*v_i)=\sum_j\tau(w_j^*w_j)$，正是规范基本构造迹的总质量。

</div>

<div data-mb-solution="ch162-ex05-answer" data-mb-for="ch162-ex05">

**162.5 解。** $M_2$ 上标准矩阵拟基为 $\sqrt2 E_{ij}$，由第 35 章及命题 162.4，指数元 $4I$，故 $d=4$。对偶期望公式 (162.7) 给 $E_M(E_{12}e_NE_{21})=\tfrac14 E_{12}E_{21}=\tfrac14 E_{11}$，而 $E_M(e_N)=\tfrac14 I$。

</div>

## 第一百六十三章

<div data-mb-solution="ch163-ex01-answer" data-mb-for="ch163-ex01">

**163.1 解。** 对正矩阵 $A$，$E(A)=\operatorname{Tr}(A)I_r/r\ge A/r$（每个特征值不超过迹）。秩一投影 $P$ 给 $E(P)=I_r/r$，在其像上任何 $c>1/r$ 的 $E(P)\ge cP$ 都不成立，故普通最优常数为 $1/r$。标准矩阵拟基指数元为 $r^2 I$，由定理 163.2 最优完全正下界为 $1/r^2$。$r=1$ 时二者一致。

</div>

<div data-mb-solution="ch163-ex02-answer" data-mb-for="ch163-ex02">

**163.2 解。** $VV^*=z_E=d1$，故 $\|V^*V\|=\|V\|^2=\|VV^*\|=d$。对逐项条件期望 $E^{(r)}$，$E^{(r)}(V^*V)=P$ 为 Gram 投影，故 $P\le I_r$。若放大后的 $E-c\,\mathrm{id}$ 为正，必有 $cV^*V\le P\le I_r$，取范数得 $cd\le1$。当 $c>1/d$ 时矛盾，所以该具体正矩阵见证不完全正。

</div>

<div data-mb-solution="ch163-ex03-answer" data-mb-for="ch163-ex03">

**163.3 解。** 陪集代表为 $0,\ldots,k-1$（加法记号）；对应拟基为 $\lambda_{\mathbb Z}(0),\ldots,\lambda_{\mathbb Z}(k-1)$。由定理 163.3，基本构造为 $M_k(L(k\mathbb Z))$，其中 $L(k\mathbb Z)\cong L(\mathbb Z)$。Jones 投影归一迹为 $1/k$，最优完全正下界同为 $1/k$。这些代数不是 ICC 因子，但有限拟基构造依旧有效。

</div>

<div data-mb-solution="ch163-ex04-answer" data-mb-for="ch163-ex04">

**163.4 解。** 记 $v_i=\lambda(g_i)$、$n_i=\lambda(h_i)\in N$（酉），新拟基为 $w_i=v_i n_i$。利用条件期望左 $N$-线性，
$$
\sum_iw_iE(w_i^*x)=\sum_i v_i n_i E(n_i^*v_i^*x)=\sum_i v_i n_i n_i^*E(v_i^*x)=x.
$$
且 $w_iw_i^*=v_iv_i^*$，故指数元仍为陪集数乘单位。

</div>

<div data-mb-solution="ch163-ex05-answer" data-mb-for="ch163-ex05">

**163.5 解。** 交叉积群酉元有限族为拟基，所以重建条件等价于 $\sum_g u_g e_N u_g^*=1$。由规范未归一迹的公式，
$$
\operatorname{Tr}_1(u_g e_Nu_h^*)=\tau(u_g u_h^*)=\tau(u_{gh^{-1}})=\delta_{g,h}.
$$
特别地每个 $g=h$ 的项迹为一，相加得基本构造单位的规范迹为 $k$，和指数元一致。

</div>

## 第一百六十四章

<div data-mb-solution="ch164-ex01-answer" data-mb-for="ch164-ex01">

**164.1 解。** $w_i^*w_j=d\,e_Nv_i^*v_j e_N=dE_N(v_i^*v_j)e_N$。对偶公式给
$$
E_M(w_i^*w_j)=E_N(v_i^*v_j).
$$
若原 Gram 取值 $\delta_{ij}1_N$，则作为 $M$ 内元素仍为 $\delta_{ij}1_M$，所以对偶拟基也是正交拟基。

</div>

<div data-mb-solution="ch164-ex02-answer" data-mb-for="ch164-ex02">

**164.2 解。** 单位即拟基，指数 $d=1$。每一步条件期望为恒等，Jones 投影等于单位，基本构造与前一层相同，所以全塔均为原因子 $M$。各层归一迹为原迹；$U_i=\sqrt d\,e_i=1$。

</div>

<div data-mb-solution="ch164-ex03-answer" data-mb-for="ch164-ex03">

**164.3 解。** $(e_i e_{i+1})^*(e_i e_{i+1})=e_{i+1}e_i e_{i+1}=d^{-1}e_{i+1}$。因 $e_{i+1}$ 是非零投影（迹为 $1/d$），范数一，故乘积范数为 $d^{-1/2}$。其平方迹为 $d^{-1}\tau(e_{i+1})=d^{-2}$。

</div>

<div data-mb-solution="ch164-ex04-answer" data-mb-for="ch164-ex04">

**164.4 解。** 递增指标乘积由 Markov 迹逐次消除右边项，故 $\tau(e_1e_2e_3)=d^{-3}$。相邻三项关系 $e_1e_2e_1=d^{-1}e_1$ 给
$$
\tau(e_1e_2e_1e_3)=d^{-1}\tau(e_1e_3)=d^{-3},\qquad
\tau(e_1e_2e_1e_2)=d^{-1}\tau(e_1e_2)=d^{-3}.
$$

</div>

<div data-mb-solution="ch164-ex05-answer" data-mb-for="ch164-ex05">

**164.5 解。** 由 ICC 假设，两群 von Neumann 代数为有限因子；有限指标拟基的指数为 $k$。Jones 塔指数逐层不变，故每步为 $k$，每个 Jones 投影的归一迹为 $1/k$。由相邻投影夹心关系，积的范数为 $1/\sqrt k$。

</div>

## 第一百六十五章

<div data-mb-solution="ch165-ex01-answer" data-mb-for="ch165-ex01">

**165.1 解。** 因 $d>1$，$[3]=d-1>0$。$\alpha_2=d/(d-1)$，故
$$
f_3=(1-e_1)-\frac d{d-1}(1-e_1)e_2(1-e_1).
$$
由 Jones 投影关系及定理 165.1，它确为投影；其迹 $\tau(f_3)=[4]/\delta^3=1-2/d$。若 $1<d<2$，此迹严格负，矛盾。

</div>

<div data-mb-solution="ch165-ex02-answer" data-mb-for="ch165-ex02">

**165.2 解。** $\delta=\sqrt2$，所以 $[1]=1,[2]=\sqrt2,[3]=1,[4]=0$。$f_2$ 的迹 $[3]/\delta^2=1/2$，$f_3$ 的迹 $[4]/\delta^3=0$。因构造 $f_3$ 只需 $[1],[2],[3]>0$，此投影合法存在；有限因子的忠实归一迹使零迹投影为零，即 $f_3=0$。

</div>

<div data-mb-solution="ch165-ex03-answer" data-mb-for="ch165-ex03">

**165.3 解。** 此时 $\delta=2$，$[0]=0,[1]=1$，若 $[n]=n,[n-1]=n-1$，则 $[n+1]=2n-(n-1)=n+1$，归纳成立。因此所有正编号均正，递推可在每个有限阶继续，且 $\tau(f_n)=[n+1]/2^n=(n+1)/2^n>0$。正迹保证每个投影非零（未由此额外证明指数四的包含存在）。

</div>

<div data-mb-solution="ch165-ex04-answer" data-mb-for="ch165-ex04">

**165.4 解。** $\delta^2=5/2$，故 $[2]=\delta>0$、$[3]=d-1=3/2>0$、$[4]=\delta(d-2)=\delta/2>0$。但
$$
[5]=d^2-3d+1=25/4-15/2+1=-1/4<0.
$$
构造 $f_4$ 所需直到 $[4]$ 的正性满足，因此存在该投影，迹为 $[5]/\delta^4<0$，矛盾。

</div>

<div data-mb-solution="ch165-ex05-answer" data-mb-for="ch165-ex05">

**165.5 解。** 取 $\theta=\pi/5$，由三角式 $[k]=\sin(k\pi/5)/\sin(\pi/5)$，$k=1,2,3,4$ 均正、$[5]=0$。于是 $f_1,f_2,f_3$ 的迹为正，而 $f_4$ 的迹 $[5]/\delta^4=0$，由忠实性 $f_4=0$。另一方面递推给 $[5]=d^2-3d+1$，故 $d$ 为 $(3\pm\sqrt5)/2$ 两根之一。因 $d\ge1$，较小根不足一，故正确根为 $(3+\sqrt5)/2$。

</div>

## 第一百六十六章

<div data-mb-solution="ch166-ex01-answer" data-mb-for="ch166-ex01">

**166.1 解。** 由复合期望与双模关系，
$$
E_P^M((v_iw_j)^*(v_kw_\ell))
=E_P^N(w_j^* E_N^M(v_i^*v_k) w_\ell)
=\delta_{ik}\delta_{j\ell}1_P.
$$
由定理 166.2 已知该乘积族是拟基，故它为正交拟基；长度为原两族长度的乘积。

</div>

<div data-mb-solution="ch166-ex02-answer" data-mb-for="ch166-ex02">

**166.2 解。** 由非零投影迹下界 $1/D=2/7$，正交投影个数最多 $\lfloor D\rfloor=3$。由完全正线性维数界，复维数至多 $\lfloor D\rfloor=3$。一个 $M_2(\mathbb C)$ 分块单独就有复维数四，超过上界，故不可能存在。普通投影个数约束本身不会排除两枚对角极小投影，因此需要较强维数论证。

</div>

<div data-mb-solution="ch166-ex03-answer" data-mb-for="ch166-ex03">

**166.3 解。** 由全矩阵第一因子的交换子性质，
$$
(M_d\otimes I_r)'\cap(M_d\otimes M_r)=I_d\otimes M_r.
$$
其复维数为 $r^2$。第 35 与 162 章给指数元 $r^2 I$、因子迹指数 $r^2$，所以维数界取等。

</div>

<div data-mb-solution="ch166-ex04-answer" data-mb-for="ch166-ex04">

**166.4 解。** 两分块复维数为四与一，故定理 166.5 给 $d\ge5$。若 $d=5$，证明中的分块质量不等式要求矩阵分块单位的迹至少 $4/5$、标量分块单位至少 $1/5$；总和必须等于一，所以只能分别恰为 $4/5,1/5$。

</div>

<div data-mb-solution="ch166-ex05-answer" data-mb-for="ch166-ex05">

**166.5 解。** 对偶包含 $M\subseteq M_1$ 有有限拟基且指数同为 $d$，故由有限拟基指数乘法，$[M_1:N]=d^2$。定理 166.5 应用于 $N\subseteq M_1$ 即得 $\dim_\mathbb C(N'\cap M_1)\le d^2$。一般 $N'\cap M$ 只是其中子代数；例如 $N=\mathbb C1\subset M_r$ 时 $N'\cap M=M_r$，而 $N'\cap M_1=M_{r^2}$，复维数分别为 $r^2$ 与 $r^4$，当 $r>1$ 时不等。

</div>

## 第一百六十七章

<div data-mb-solution="ch167-ex01-answer" data-mb-for="ch167-ex01">

**167.1 解。** 由引理 167.1，任何 $h\ne e$ 在 $H$ 内的共轭轨道无限。若 $h$ 为非单位中心元，其 $H$ 共轭轨道只有它自己，矛盾，故中心平凡。证明仅使用有限个左陪集 $g_iH$ 分解 $G$，对任意 $g_i h$ 的共轭写成 $g_i$ 平移后的 $H$ 共轭，不使用 $H$ 正规。

</div>

<div data-mb-solution="ch167-ex02-answer" data-mb-for="ch167-ex02">

**167.2 解。** 若 $na=a u n u^*$，则右乘 $u$ 得 $n(au)=(au)n$ 对所有 $n\in N$ 成立。因因子中心为标量，$au=c1$，故 $a=cu^*$。反向任取 $a=cu^*$，有 $a\alpha(n)=cu^*u n u^*=n a$，故所有这样的元素确为相应一维空间。

</div>

<div data-mb-solution="ch167-ex03-answer" data-mb-for="ch167-ex03">

**167.3 解。** 外部作用定理给 $N'\cap M=\mathbb C1$，复维数一；对偶相对交换子反同构给 $\dim_\mathbb C(M'\cap M_1)=1$（因含幺而只能标量）。原包含指数 $k$、对偶包含指数亦 $k$，故 $[M_1:N]=k^2$。由维数线性上界，$\dim_\mathbb C(N'\cap M_1)\le k^2$。不能由前两个交换子都一维就断言远一层交换子仍一维。

</div>

<div data-mb-solution="ch167-ex04-answer" data-mb-for="ch167-ex04">

**167.4 解。** 平凡作用由诚实表示 $w_g=1$ 实现，故 $N\rtimes F\cong N\bar\otimes L(F)$，相对交换子为 $1\otimes L(F)$，维数 $k$。规范群酉元拟基给指数元 $k1$，最优完全正下界 $1/k$。因 $F$ 非平凡，$L(F)$ 中的中心投影 $k^{-1}\sum_g\lambda_F(g)$ 非零且非单位（其迹为 $1/k$），故交叉积具有非平凡中心，不是因子。

</div>

<div data-mb-solution="ch167-ex05-answer" data-mb-for="ch167-ex05">

**167.5 解。** 若 $x=\sum a_g u_g$ 与所有 $n\in N$ 交换，则由系数唯一性 $n a_g=a_g\alpha_g(n)$。外部 $\alpha_g$ 的该交织空间由引理 167.3 为零。若 $\alpha_g(n)=u_g' n (u_g')^*$ 由 $N$ 内某酉元 $u_g'$ 实现，则练习 167.2 给可选系数空间为 $\mathbb C (u_g')^*$，实际恰一维。对不同 $g$ 的系数独立，因为每个 Fourier 候选系数满足上述等式已足以使整个有限和与 $N$ 交换。这里不需要假定这些内部作用的实现酉元组成诚实群表示。

</div>

## 第一百六十八章

<div data-mb-solution="ch168-ex01-answer" data-mb-for="ch168-ex01">

**168.1 解。** $\Omega=\operatorname{diag}(\sqrt p,\sqrt{1-p})$，故 $E_{12}\Omega=\sqrt{1-p}\,E_{12}$，$\Omega E_{12}=\sqrt p\,E_{12}$。所以左乘矩阵可取 $(1-p)^{-1/2}E_{12}$，右乘矩阵可取 $p^{-1/2}E_{12}$。严格正性使两系数有限。

</div>

<div data-mb-solution="ch168-ex02-answer" data-mb-for="ch168-ex02">

**168.2 解。** $\varphi_j(E_{11})=p$、$\varphi_j(E_{22})=1-p$。$E_1$ 对第 2、3 位都取尾部态，故输出 $p(1-p)L_1(E_{12})$。$E_2$ 保留前两位，只对第 3 位取态，故为 $(1-p)L_1(E_{12})L_2(E_{11})$。

</div>

<div data-mb-solution="ch168-ex03-answer" data-mb-for="ch168-ex03">

**168.3 解。** 取 $D=\operatorname{diag}(1,0)$，则 $\Omega=D^{1/2}=E_{11}$。非零矩阵 $E_{22}$ 的左乘算子使参考向量为零，因为 $E_{22}E_{11}=0$。所以它不是分离向量；证明忠实乘积态所依靠的局部右乘作用稠密性也不能直接沿用。严格正密度矩阵的假设因此具有实际作用。

</div>

<div data-mb-solution="ch168-ex04-answer" data-mb-for="ch168-ex04">

**168.4 解。** 由嵌套子空间的正交投影性质 $Q_mQ_n=Q_nQ_m=Q_m$，利用 (168.1) 得 $E_m(E_n(x))\Omega=E_m(x)\Omega$，反向复合同样。由 $\Omega$ 分离性，二者在算子上相等。又 $(E_n(x)-x)\Omega=Q_n(x\Omega)-x\Omega$，是 $x\Omega$ 到递增闭子空间的距离，故该范数随 $n$ 递减。

</div>

<div data-mb-solution="ch168-ex05-answer" data-mb-for="ch168-ex05">

**168.5 解。** $P_j$ 两两交换且 $P_j^2=P_j$，故
$$
e^{uN_n}=\prod_{j=1}^n (1+(e^u-1)P_j),
\quad
\varphi(e^{uN_n})=(1-p+pe^u)^n.
$$
求导在 $u=0$ 处得均值 $np$、二阶矩 $np+n(n-1)p^2$，故方差 $np(1-p)$。

</div>

## 第一百六十九章

<div data-mb-solution="ch169-ex01-answer" data-mb-for="ch169-ex01">

**169.1 解。** 模特征值为密度特征值的两两比值；不同值为 $\{1,2,1/2,3,1/3,3/2,2/3\}$。$E_{13}$ 的比值为 $1/3$，$E_{32}$ 为 $3/2$，因此模作用分别为 $(1/3)^{is}E_{13}$、$(3/2)^{is}E_{32}$。

</div>

<div data-mb-solution="ch169-ex02-answer" data-mb-for="ch169-ex02">

**169.2 解。** 所有有限激发只贡献有限个 $r,r^{-1},s,s^{-1}$ 因子，且奇偶位置都无穷多，可为任意整数 $k,\ell$ 选择足够多相应正或负比值的激发，所以全部对角特征值正是 $r^ks^\ell$。若 $\log r/\log s=a/b$、$a,b$ 为互素正整数，令 $h=\log r/a=\log s/b>0$，由 Bézout 恒等式 $k\log r+\ell\log s$ 恰取 $h\mathbb Z$，故谱为 $\{0\}\cup\{e^{hm}:m\in\mathbb Z\}$。若比值无理，整数线性组合 $k\log r+\ell\log s$ 在 $\mathbb R$ 稠密：由鸽巢原理对比值的分数部分可得到任意小的非零整数线性组合，再取其整数倍逼近任意给定实数，误差小于该小组合的绝对值。因此正特征值集合在 $(0,\infty)$ 中稠密，闭包为 $[0,\infty)$，由定理 169.2 即谱。

</div>

<div data-mb-solution="ch169-ex03-answer" data-mb-for="ch169-ex03">

**169.3 解。** 若 $\xi=\sum c_{\mathbf k}e_{\mathbf k}$ 在 $\Delta_\varphi^{1/2}$ 定义域，则 $\sum |c_{\mathbf k}|^2$ 与 $\sum \Lambda_{\mathbf k}|c_{\mathbf k}|^2$ 都有限。有限项截断 $\xi_n$ 的向量范数差和平方根像范数差同时趋零，故有限激发基线性张成为图范数核。Hilbert 空间还允许有无穷多个非零基系数的平方可和向量，这些向量一般不在代数的有限线性张成中，所以稠密性不等于代数张成全部。

</div>

<div data-mb-solution="ch169-ex04-answer" data-mb-for="ch169-ex04">

**169.4 解。** $\varphi$ 下均值 $3/4$，频率方差 $3/(16n)$，而 $1-q_n$ 表示偏离均值至少 $1/8$。Chebyshev 给
$$
\varphi(1-q_n)\le \frac{3/(16n)}{(1/8)^2}=\frac{12}{n}.
$$
若假设正规归一迹存在，它在局部的频率均值 $1/2$、方差 $1/(4n)$。$q_n$ 的频率至少超过 $5/8$（开区间端点差别不影响这个界），偏离 $1/2$ 至少 $1/8$，故 $\tau(q_n)\le 16/n$。两者均趋零，正是反证所需的相反集中现象。

</div>

<div data-mb-solution="ch169-ex05-answer" data-mb-for="ch169-ex05">

**169.5 解。** 模自同构在局部 $E_{12}$ 上乘以 $r^{is}$，在 $E_{21}$ 上乘以其逆，在对角矩阵上恒等。如果群作用整体恒等，则 $E_{12}$ 的系数必须等于一，即 $s\log r\in2\pi\mathbb Z$。反向该条件保证所有局部矩阵单位都逐点固定，而局部代数强生成 $M$，所以整体恒等。若时间不满足条件，自同构非恒等；但非恒等的自同构仍可能由代数内某酉元共轭实现，因此这个计算不能直接推出其他时刻必为外部，还需要另外证明无法由内酉实现。

</div>

## 第一百七十章

<div data-mb-solution="ch170-ex01-answer" data-mb-for="ch170-ex01">

**170.1 解。** 因 $h\ge n^{-1}p_n$，由迹单调性 $\mathrm{Tr}(h)\ge n^{-1}\mathrm{Tr}(p_n)$。而 $\mathrm{Tr}(h)=1$，故 $\mathrm{Tr}(p_n)\le n$。当 $n\to\infty$ 时上界本身发散，因此由正规性 $\mathrm{Tr}(1)=\lim_n\mathrm{Tr}(p_n)$ 可以是无穷，没有统一有限上界。

</div>

<div data-mb-solution="ch170-ex02-answer" data-mb-for="ch170-ex02">

**170.2 解。** $h$ 为严格正支撑为一的迹类对角算子，$\mathrm{Tr}(h)=\sum_{j\ge1}2^{-j}=1$，故 $\psi(a)=\mathrm{Tr}(h^{1/2}a h^{1/2})$ 是正规归一态。若 $a\ge0$ 且其值为零，则所有 $\langle e_j,a e_j\rangle$ 均零，因为权重 $2^{-j}>0$；于是 $a^{1/2}e_j=0$ 对每个 $j$ 成立，故 $a=0$，忠实。由定理 170.5，
$$
\sigma_s^\psi(E_{ab})=(2^{-a}/2^{-b})^{is}E_{ab}=2^{is(b-a)}E_{ab}.
$$
实施者 $h^{is}$ 的各对角值均为模长一的复数，因而是 $B(\ell^2(\mathbb N))$ 中有界酉元，即使 $h^{-1}$ 是无界算子。

</div>

<div data-mb-solution="ch170-ex03-answer" data-mb-for="ch170-ex03">

**170.3 解。** 在联合谱截断 $[1/n,n]^2$ 中，$D^{1/2}$ 的乘子为 $\sqrt{\lambda/\mu}$，最大值不超过 $n$、最小值不小于 $1/n$。因此在 $Q_n K$ 上它是有界正可逆算子，范数以及逆范数都不超过 $n$；这正是图范数核证明中的统一截断控制。

</div>

<div data-mb-solution="ch170-ex04-answer" data-mb-for="ch170-ex04">

**170.4 解。** 密度为 $h=\mathrm{Tr}(1)^{-1}1$。左、右关于它的联合谱坐标都等于同一个正常数，故比值恒一，$\Delta_\psi=I$。$h^{is}$ 是标量酉元，所以 (170.3) 给每个模时间的模自同构都为恒等。

</div>

<div data-mb-solution="ch170-ex05-answer" data-mb-for="ch170-ex05">

**170.5 解。** 局部公式给 $\sigma_s(E_{12})=(p/(1-p))^{is}E_{12}$。因为比值不等于一，可取 $s=\pi/\log(p/(1-p))$，此时矩阵单位被乘以 $-1$，故模自同构非恒等。但是每个时刻均由矩阵酉元 $h^{is}$ 共轭实现，因而内部。该代数甚至有普通有限矩阵迹，这表明模群非恒等只是状态可能非迹的表现，排除半有限迹需要更强的外部模自同构条件。

</div>

## 第一百七十一章

<div data-mb-solution="ch171-ex01-answer" data-mb-for="ch171-ex01">

**171.1 解。** $D^{-1/2}E_{12}D^{1/2}=\sqrt{q/p}\,E_{12}$，而 $D^{-1/2}E_{21}D^{1/2}=\sqrt{p/q}\,E_{21}$。分别利用参考向量的右乘表达和右作用与 $M$ 交换，得
$$
\|a b_n\Omega\|\le\sqrt{q/p}\,\|a\Omega\|,\qquad
\|a c_n\Omega\|\le\sqrt{p/q}\,\|a\Omega\|.
$$
两者都独立于位置 $n$，但界并不相同。

</div>

<div data-mb-solution="ch171-ex02-answer" data-mb-for="ch171-ex02">

**171.2 解。** 对每个局部右乘算子 $R$，因其与 $a,b_n$ 都交换，有
$$
[a,b_n]R\Omega=R[a,b_n]\Omega\to0.
$$
这些向量线性张成稠密，而所有交换子的算子范数统一不超过 $2\|a\|$，故强收敛到零。这里唯一用到的状态平方范数估计是已经严格建立的 (171.2) 以及左乘有界性；它们来自具体参考向量和右作用交换，而不要求 $\varphi$ 具有迹性质。

</div>

<div data-mb-solution="ch171-ex03-answer" data-mb-for="ch171-ex03">

**171.3 解。** 记 $u_m=E_m(u)$，则 $\|(u-u_m)\Omega\|\to0$。当 $n>m$，张量因子独立给
$$
\|P_n u_m\Omega\|=\|u_m\Omega\|\|P_n\Omega\|
=\sqrt p\,\|u_m\Omega\|.
$$
因 $\|P_n\|\le1$，有 $\big|\|P_nu\Omega\|-\|P_nu_m\Omega\|\big|\le\|(u-u_m)\Omega\|$。再让 $m\to\infty$ 且 $n>m$，利用 $\|u_m\Omega\|\to1$，得到所述极限。

</div>

<div data-mb-solution="ch171-ex04-answer" data-mb-for="ch171-ex04">

**171.4 解。** 比值 $r=4$，由定理 171.4，内部时间为 $\{2\pi k/\log4:k\in\mathbb Z\}$，其实都是恒等时间。给定 $s=\pi/\log4$ 时 $r^{is}=-1$，并非一，故模自同构外部。

</div>

<div data-mb-solution="ch171-ex05-answer" data-mb-for="ch171-ex05">

**171.5 解。** 当 $p=q=1/2$ 时，$r=1$，因此每个模时间都有 $r^{is}=1$，尾部矩阵单位不会被施加非平凡相位，外部性反证中的右侧极限 $|r^{is}-1|\sqrt q$ 始终等于零，不与渐近交换矛盾。此时乘积态为忠实正规归一迹，且无穷个全矩阵局部代数使有限因子无限维，得到超有限 II$_1$ 因子。相比之下非均匀二阶乘积有外部模时间，不能具有忠实正规半有限迹，故为 III 型。

</div>

## 第一百七十二章

<div data-mb-solution="ch172-ex01-answer" data-mb-for="ch172-ex01">

**172.1 解。** 由于 $\binom30,\binom31,\binom32,\binom33$ 分别为 $1,3,3,1$，有
$$
A_3\cong\mathbb C\oplus M_3(\mathbb C)\oplus M_3(\mathbb C)\oplus\mathbb C.
$$
各块权重依次为 $q^3,3pq^2,3p^2q,p^3$，和为 $(p+q)^3=1$。复维数为 $1^2+3^2+3^2+1^2=20$。

</div>

<div data-mb-solution="ch172-ex02-answer" data-mb-for="ch172-ex02">

**172.2 解。** 第 169 章的局部模公式给 $\sigma_s(L(E_{12}))=r^{is}L(E_{12})$。因 $r>1$，存在非单位相位，故该非零单位不为模固定点。另一方面两位置的 $E_{12}$ 和 $E_{21}$ 分别乘以 $r^{is}$、$r^{-is}$，张量乘积的相位为一，故属于中心化子。它是有限张量矩阵代数中的非零矩阵单位，其初投影为 $E_{22}\otimes E_{11}$、终投影为 $E_{11}\otimes E_{22}$，确实非零。

</div>

<div data-mb-solution="ch172-ex03-answer" data-mb-for="ch172-ex03">

**172.3 解。** 原次数 $k$ 子空间维数 $\binom nk$。张量第二种向量时进入 $n+1$ 头的次数 $k$ 分块，张量第一种向量时进入次数 $k+1$ 分块，两部分秩均为 $\binom nk$。第一部分态权重为 $\binom nk p^k q^{n+1-k}=q\varphi(z_{n,k})$，第二部分为 $\binom nk p^{k+1}q^{n-k}=p\varphi(z_{n,k})$；其和为 $\varphi(z_{n,k})$，等价于乘积态与头部嵌入相容。

</div>

<div data-mb-solution="ch172-ex04-answer" data-mb-for="ch172-ex04">

**172.4 解。** 令 $a'=w_naw_n^*$。由置换保态，$\varphi((a')^*a')=\varphi(a^*a)$ 且 $\varphi(a')=\varphi(a)$。由于 $a,a'$ 位于互不相交的有限张量位置，$\varphi(a^*a')=\varphi(a^*)\varphi(a')=|\varphi(a)|^2$，并且反向交叉项为其共轭。因此
$$
\varphi((a-a')^*(a-a'))=2\varphi(a^*a)-2|\varphi(a)|^2.
$$
定义始终用 $a^*a$ 的平方范数且保留伴随，并不需要 $a=a^*$。

</div>

<div data-mb-solution="ch172-ex05-answer" data-mb-for="ch172-ex05">

**172.5 解。** 在任一局部位置，$\varphi(E_{12}E_{21})=\varphi(E_{11})=p$，而 $\varphi(E_{21}E_{12})=\varphi(E_{22})=q\ne p$，故全代数上的 $\varphi$ 不是迹。若 $a,b\in M_\varphi$，按中心化子定义 $\varphi(ab)=\varphi(ba)$；结合忠实、正规、归一性，$\varphi|_{M_\varphi}$ 确为忠实正规归一迹。

</div>

## 第一百七十三章

<div data-mb-solution="ch173-ex01-answer" data-mb-for="ch173-ex01">

**173.1 解。** $E_{12}$ 次数一、$E_{21}$ 次数负一、对角矩阵单位次数零，因此三者分别为 $2,0,-1$。由 (173.2) 取伴随改变次数符号，对偶伴随的次数分别为 $-2,0,1$。

</div>

<div data-mb-solution="ch173-ex02-answer" data-mb-for="ch173-ex02">

**173.2 解。** $b_1$ 次数一、$b_1^*$ 次数负一、$P_2$ 次数零，故 $\mathcal E_1(a)=b_1,\mathcal E_{-1}(a)=b_1^*,\mathcal E_0(a)=P_2$，其他次数均零。对 $N\ge1$，由权重公式，
$$
F_N(a)=P_2+\frac{N}{N+1}(b_1+b_1^*).
$$

</div>

<div data-mb-solution="ch173-ex03-answer" data-mb-for="ch173-ex03">

**173.3 解。** 不同次数的三个向量正交，平方范数之和为
$$
\|b_1\Omega\|^2+\|b_1^*\Omega\|^2+\|P_2\Omega\|^2
=q+p+p=1+p.
$$
有限矩阵直接计算：$a$ 自伴，$b_1^2=(b_1^*)^2=0$ 且 $b_1b_1^*+b_1^*b_1=1$，$P_2^2=P_2$。交叉项因两位置独立及 $\varphi(b_1+b_1^*)=0$ 全部为零，故 $\varphi(a^2)=1+p$，一致。

</div>

<div data-mb-solution="ch173-ex04-answer" data-mb-for="ch173-ex04">

**173.4 解。** 由迹缩放 $\varphi(vv^*)=r^k\varphi(v^*v)$，而投影 $vv^*\le1$，故 $\varphi(v^*v)\le r^{-k}$. 若 $v^*v=1$，其迹为一，但 $k>0$ 时 $r^{-k}<1$，矛盾。所以正次数非零部分等距不能为等距算子。

</div>

<div data-mb-solution="ch173-ex05-answer" data-mb-for="ch173-ex05">

**173.5 解。** 由命题 172.1，$E_n$ 与模群逐个时刻交换。故若 $a\in M_k$，$\sigma_s(E_n(a))=E_n(\sigma_s(a))=r^{iks}E_n(a)$，得到 $E_n(a)\in M_n\cap M_k$。另外 $E_n$ 正规，可交换超弱积分；由于 (173.3) 的强星积分也具有同一超弱积分值，所以
$$
E_n(\mathcal E_k(a))=\frac1T\int_0^T r^{-iks} E_n(\sigma_s(a))\,ds
=\mathcal E_k(E_n(a)).
$$
最后第 168 章的 $E_n(a)\to a$ 强星逼近中各项已经具有相同次数，从而得所求稠密性。

</div>

## 第一百七十四章

<div data-mb-solution="ch174-ex01-answer" data-mb-for="ch174-ex01">

**174.1 解。** $w$ 的初投影为 $f'$、终投影为 $g'$。利用 $s_i$ 的终投影为 $f'$、$t_i$ 的初投影为 $g'$，
$$
w_i^*w_i=s_i^*w^*t_i^*t_i w s_i
=s_i^*w^*g'w s_i=s_i^*f's_i=f_i,
$$
而
$$
w_iw_i^*=t_i w f' w^* t_i^*=t_i g't_i^*=g_i.
$$
对 $i\ne j$，因终投影正交，$w_i^*w_j=w_i^*g_i g_jw_j=0$；初投影正交同样给 $w_iw_j^*=0$，所以有限和是所需等距。

</div>

<div data-mb-solution="ch174-ex02-answer" data-mb-for="ch174-ex02">

**174.2 解。** $e_{k+1}=v^k e v^{*k}\le v^k1v^{*k}=e_k$。迭代缩迹式给 $\tau(e_k)=\tau(\beta^k(1))=\lambda^k$。由 $\lambda<1$，正规迹在递减投影列上连续，得 $\tau(\bigwedge_k e_k)=0$，而归一迹忠实，故交投影为零。

</div>

<div data-mb-solution="ch174-ex03-answer" data-mb-for="ch174-ex03">

**174.3 解。** 不妨 $m\ge n$，由单射直极限识别可知 $y=\beta^{m-n}(x)$。因此
$$
\lambda^{-m}\tau(y)=\lambda^{-m}\lambda^{m-n}\tau(x)=\lambda^{-n}\tau(x),
$$
得相容性。$\mathrm{Tr}(p_n)=\lambda^{-n}$，而 $p_{n+1}\ge p_n$，故差投影迹为 $\lambda^{-(n+1)}-\lambda^{-n}=(1-\lambda)\lambda^{-(n+1)}$。

</div>

<div data-mb-solution="ch174-ex04-answer" data-mb-for="ch174-ex04">

**174.4 解。** 对 $j_n(x)$，使用直极限恒等式，
$$
W(\sqrt\lambda\,j_{n+1}(x))
=j_{n+1}(\beta(x))=j_n(x).
$$
反方向，将候选逆应用于 $\lambda^{-1/2}j_n(\beta(x))$，得到 $j_{n+1}(\beta(x))=j_n(x)$。因此在稠密代数并上二者互逆，并由酉延拓为全 Hilbert 空间互逆。

</div>

<div data-mb-solution="ch174-ex05-answer" data-mb-for="ch174-ex05">

**174.5 解。** $p_n,p_{n+1}$ 均有限迹，值分别为 $\lambda^{-n},\lambda^{-(n+1)}$，严格不同。Murray–von Neumann 等价保持任一迹（若 $u^*u=p_n,uu^*=p_{n+1}$ 则迹性给相等），故它们不等价。另一方面由直极限嵌入恒等式，$\alpha(p_{n+1})=j_{n+1}(\beta(1))=j_n(1)=p_n$。这并不矛盾，因为自同构可以缩放半有限迹，而不是保持其选定归一化，当前 $\mathrm{Tr}\circ\alpha=\lambda\mathrm{Tr}$。

</div>

## 第一百七十五章

<div data-mb-solution="ch175-ex01-answer" data-mb-for="ch175-ex01">

**175.1 解。** 对仅第 $n$ 坐标非零的向量，$U^j$ 把该向量移至第 $n+j$ 坐标，而 $\pi(b_j)$ 在该坐标乘以 $\alpha^{-(n+j)}(b_j)$。故
$$
i_m^*(b_jU^j)i_n=
\begin{cases}
\alpha^{-m}(b_j),&m=n+j,\\
0,&m\ne n+j.
\end{cases}
$$
特别在 $m=n=0$，只有 $j=0$ 才可能非零，故非零 Fourier 次数的规范期望为零。

</div>

<div data-mb-solution="ch175-ex02-answer" data-mb-for="ch175-ex02">

**175.2 解。** 由 $Up=\alpha(p)U$ 及 $\alpha(p)\le p$，归纳得 $v_0^j=U^jp$。于是
$$
v_0^j(v_0^*)^j=U^jp U^{-j}=\alpha^j(p),\qquad
(v_0^*)^jv_0^j=p U^{-j}U^jp=p.
$$
迹缩放给 $\mathrm{Tr}(\alpha^j(p))=\lambda^j\mathrm{Tr}(p)=\lambda^j$。

</div>

<div data-mb-solution="ch175-ex03-answer" data-mb-for="ch175-ex03">

**175.3 解。** $v^*av=\beta^{-1}(eae)$，所以 $v^*avb=\beta^{-1}(eae)b\in N$；而 $avbv^*=a\beta(b)$ 也属于 $N$。在角模型中，$v_0v_0^*=\alpha(p)=j_0(e)$ 且 $v_0xv_0^*=\alpha(x)=j_0\beta(j_0^{-1}(x))$ 对 $x\in N_0$ 成立。将上述等式中 $a,b,e$ 分别换成其 $j_0$ 像，就得到完全相同的转换公式。

</div>

<div data-mb-solution="ch175-ex04-answer" data-mb-for="ch175-ex04">

**175.4 解。** $v_0^*v_0=p$、$v_0v_0^*=\alpha(p)$ 都属于 $N_0$，因此规范期望保持它们。故 $\psi(v_0^*v_0)=\mathrm{Tr}(p)=1$，$\psi(v_0v_0^*)=\mathrm{Tr}(\alpha(p))=\lambda<1$。两者不同说明 $\psi$ 非迹。迹 $\mathrm{Tr}$ 只定义在 $B$ 上，交叉积自同构按 $\lambda$ 缩放它而非保持它，故不能把规范期望后的迹状态自动当成整个角上的迹。

</div>

<div data-mb-solution="ch175-ex05-answer" data-mb-for="ch175-ex05">

**175.5 解。** 记 $e_j=v^jv^{*j}=\beta^j(1)$，有 $a_jv^j=a_j e_j v^j$，所以系数在补投影上的部分可以任意改变而不影响该项。若 $a_jv^j=b_jv^j$，右乘 $v^{*j}$ 得 $a_j e_j=b_j e_j$。反向若这些压缩行相同，乘 $v^j$ 即还原原项，故压缩系数唯一。角模型中只需将 $v,e_j$ 换成 $v_0,\alpha^j(p)=j_0(e_j)$，逐项完全相同。这也解释了代数同构时只需匹配各次数的压缩系数，而非任意未压缩系数。

</div>

## 第一百七十六章

<div data-mb-solution="ch176-ex01-answer" data-mb-for="ch176-ex01">

**176.1 解。** $h^{-1}=b^{-5}a^{-1}$。依次共轭得到
$$
a b^5 a b^{-5}a^{-1},\qquad
a b^{-2} a^{-1},\qquad
a b^5 a^{-1} b a b^{-5}a^{-1}.
$$
由于 $a,b$ 是不同自由生成元，这些字在各连接处已经约化，且每个的首字母 $a$、末字母 $a^{-1}$。

</div>

<div data-mb-solution="ch176-ex02-answer" data-mb-for="ch176-ex02">

**176.2 解。** $D'$ 中的非空字首字母既不是 $b$ 也不是 $b^{-1}$，所以左乘 $b^2$ 或 $b^4$ 不发生消去，并且开头连续的正 $b$ 字母段长度分别恰为二、四，因此不可能为同一约化字。对空字，左乘结果分别是纯幂 $b^2,b^4$，开头连续段长度仍各为二、四，结论保持。

</div>

<div data-mb-solution="ch176-ex03-answer" data-mb-for="ch176-ex03">

**176.3 解。** 要使上界严格小于 $1/10$，需 $6/\sqrt n<1/10$，即 $\sqrt n>60$ 或 $n>3600$。所以例如取 $n=3601$ 即充分；这只是由该统一估计给出的充足次数，并不说明实际最优平均次数。

</div>

<div data-mb-solution="ch176-ex04-answer" data-mb-for="ch176-ex04">

**176.4 解。** 因非单位群元的规范迹均为零，$\tau(x)=3$。正则表示的向量 $\lambda_a\delta_e,\lambda_b\delta_e,\delta_e$ 两两正交，故
$$
\tau(x^*x)=\|x\delta_e\|^2=|2|^2+|-1|^2+|3|^2=14.
$$
Powers 标量平均定理保证可用群酉元共轭的有限等权平均任意接近 $3\,1$。

</div>

<div data-mb-solution="ch176-ex05-answer" data-mb-for="ch176-ex05">

**176.5 解。** 若存在非零星同态 $\pi:C_r^*(F_2)\to\mathbb C$，其核是闭双边理想。由单纯性且 $\pi$ 非零，核只能为零，于是原代数单射到一维代数，矛盾，因为例如 $1,\lambda_a$ 作用于 $\delta_e$ 给不同规范基向量，线性独立。全群代数定义允许任意酉表示，特别是平凡表示，因而确有到 $\mathbb C$ 的星同态；约化代数是特定左正则表示下的范数完成，不能预设所有群表示都在该范数下连续。

</div>

## 第一百七十七章

<div data-mb-solution="ch177-ex01-answer" data-mb-for="ch177-ex01">

**177.1 解。** 任意两个单点集合由左平移互相得到，故有相同均值 $c\ge0$。无限群可选任意多个不同点，其有限并质量为 $nc\le1$，让 $n$ 任意大即得 $c=0$。但 $m$ 只假设有限可加，不保证可数可加（甚至群可不可数），故不能把全群的均值写成全部单点质量之和。

</div>

<div data-mb-solution="ch177-ex02-answer" data-mb-for="ch177-ex02">

**177.2 解。** 若 $w$ 不以 $a^{-1}$ 开头（含空字），则 $aw$ 约化时首字母 $a$ 保留，所以属于 $C_a$，其中 $w=e$ 时得到单字母 $a$。反向，若 $v\in C_a$，删去首字母 $a$ 后得到的尾字 $w$ 必不以 $a^{-1}$ 起始，否则原字不约化；若 $v=a$，得到 $w=e$ 也在补集内。于是 $v=aw$，两向包含成立。

</div>

<div data-mb-solution="ch177-ex03-answer" data-mb-for="ch177-ex03">

**177.3 解。** 有限均值使定义变成
$$
E(T)=\frac1{|G|}\sum_{g\in G}\rho_g T\rho_g^*.
$$
每项为含幺星自同构，平均完全正含幺；再对其作任意 $\rho_h$ 共轭，相当于令 $g\mapsto hg$ 置换求和指标，故像属于 $\rho(G)'=L(G)$。若 $T$ 已在 $L(G)$，每个共轭都保持 $T$，所以 $E(T)=T$。

</div>

<div data-mb-solution="ch177-ex04-answer" data-mb-for="ch177-ex04">

**177.4 解。** 反向构造 $m=\tau\circ E\circ(f\mapsto M_f)$ 为状态；状态对有限不交指标函数之和的线性已经给有限可加性。不变性由群酉元乘法域推出，均不涉及正规性或可数可加性。若无限群上的这样的 $m$ 为正规状态，则由练习 177.1，任意有限点集的均值均为零；有限点集指标函数的递增网超弱上确界为单位，正规性推出 $m(1)=0$，与状态归一性矛盾。

</div>

<div data-mb-solution="ch177-ex05-answer" data-mb-for="ch177-ex05">

**177.5 解。** 单纯性和唯一迹由定理 176.1 的 Powers 分割、176.2 的正交平均、176.4 的任意元素平均及 176.5 的两个代数后果得到。非核性则由定理 177.2 的不变均值反证和定理 177.6 的完全正矩阵逼近必给不变均值得到不存在此逼近，再使用第 177.4 节的标准外部输入“核性推出完全正矩阵逼近”。$L(F_2)$ 非超有限性由定理 177.2、177.3/推论 177.4 给非可注入，并由定理 177.5 证明超有限有限代数可注入取逆否。四项中使用所问外部逆向定理的是非核性；其余所述证明链并不需要这个逆向定理。

</div>

## 第一百七十八章

<div data-mb-solution="ch178-ex01-answer" data-mb-for="ch178-ex01">

**178.1 解。** $b^i a^{-1}b^{3-i}$ 的整数幂约化依次为
$$
b a^{-1}b^2,\quad b^2 a^{-1}b,\quad b^3a^{-1},\quad b^4 a^{-1}b^{-1}.
$$
右侧消去只影响末尾的 $b$ 幂，不能消去中间 $a^{-1}$，故初始正 $b$ 段的长度分别为一、二、三、四，类别不同。

</div>

<div data-mb-solution="ch178-ex02-answer" data-mb-for="ch178-ex02">

**178.2 解。** 十个 $b^i A b^{-i}$ 不交且各质量 $m(A)$，故 $10m(A)\le1$，即 $m(A)\le1/10$。同理 $m(B)\le1/10$。但 $A\sqcup B=G^\times$，故 $1=m(A)+m(B)\le1/5$，矛盾。

</div>

<div data-mb-solution="ch178-ex03-answer" data-mb-for="ch178-ex03">

**178.3 解。** $n=4$ 时有 $(1-1/\sqrt2)\|\xi\|_2\le4(\delta_a^2+\delta_b^2)^{1/2}$，所以常数为 $4/(1-1/\sqrt2)=8+4\sqrt2\approx13.66$，小于十六。这仅优化了同一粗略估计的一个参数选择，并不是对实际谱隙最优常数的证明。

</div>

<div data-mb-solution="ch178-ex04-answer" data-mb-for="ch178-ex04">

**178.4 解。** $a,b$ 非单位且不同，故 $\tau(x)=0$、$\|x\|_2^2=2$。$[\lambda_a,x]=\lambda_{ab}-\lambda_{ba}$，$[\lambda_b,x]$ 为其负值。因 $ab,ba$ 是不同群字，每个交换子的平方范数为二，总和为四。不等式在本例为 $\sqrt2\le32$，成立但并不尖锐。

</div>

<div data-mb-solution="ch178-ex05-answer" data-mb-for="ch178-ex05">

**178.5 解。** 推论 178.5 给 $\|u_n-\tau(u_n)1\|_2\to0$。又
$$
\|u_n-\tau(u_n)1\|_2^2=1-|\tau(u_n)|^2
$$
因为 $u_n$ 为酉元且迹归一，故 $|\tau(u_n)|\to1$，不能所有迹均为零，甚至不能沿该序列迹模趋零。

</div>

## 第一百七十九章

<div data-mb-solution="ch179-ex01-answer" data-mb-for="ch179-ex01">

**179.1 解。** 对任意 $\varepsilon>0$，取 $m$ 使 $\sup_n\|x_n^{(m)}-x_n\|<\varepsilon$，所以 $\|x_n\|_2\le\|x_n^{(m)}\|_2+\varepsilon$。沿超滤取极限，第一项趋零，左侧不超过 $\varepsilon$。令 $\varepsilon\to0$ 得所述极限零。

</div>

<div data-mb-solution="ch179-ex02-answer" data-mb-for="ch179-ex02">

**179.2 解。** 常数序列逐坐标乘法与伴随，故为星同态。其超滤平方范数恒为 $\|a\|_2$，由忠实迹知在理想中仅当 $a=0$，故单射。其超滤迹正是 $\tau(a)$。对有界标量序列 $(c_n)$，取 $c=\lim_\omega c_n$，则 $\|c_n1-c1\|_2=|c_n-c|\to_\omega0$，所以商类等于 $c1$。

</div>

<div data-mb-solution="ch179-ex03-answer" data-mb-for="ch179-ex03">

**179.3 解。** 两个 Pauli 酉元分别是固定位置矩阵单位的线性组合，命题 179.4 给它们中心化任意固定元素。又每个位置 $u_nv_n=-v_nu_n$，所以 $[u_n,v_n]=2u_nv_n$，而 $u_nv_n$ 为酉元，故 $\|[u_n,v_n]\|_2=2$。交换子沿超滤范数恒二，故不属于理想，两超积类不交换。

</div>

<div data-mb-solution="ch179-ex04-answer" data-mb-for="ch179-ex04">

**179.4 解。** 用 (178.2) 及假设得 $\|x_n-\tau(x_n)1\|_2\to_\omega0$，其平方恰为 $\tau(x_n^*x_n)-|\tau(x_n)|^2$。所以超滤极限为零，商类等于有界标量序列 $(\tau(x_n)1)$ 的类；由练习 179.2 得其为常数标量。这里无需再测试其他元素。

</div>

<div data-mb-solution="ch179-ex05-answer" data-mb-for="ch179-ex05">

**179.5 解。** 取 $u_n=1_P\otimes(f_{11}^{(n)}-f_{22}^{(n)})$。它为酉元、乘积迹零，且由定理 179.6 的同一尾部近似论证，任意固定 $x\in P\bar\otimes R$ 均有 $\|[x,u_n]\|_2\to0$。给任意有限集，可同时取足够大的 $n$ 使每项小于给定 $\varepsilon$，故有 Gamma 性质。这只是张量结构产生 Gamma 的正向构造，不能反过来推出所有 Gamma 因子均吸收 $R$；那需要额外结构定理。

</div>

## 第一百八十章

<div data-mb-solution="ch180-ex01-answer" data-mb-for="ch180-ex01">

**180.1 解。** $g,h$ 都以 $a$ 起始，但下一个字母分别为 $b,b^{-1}$，公共初始路径长度为一。两条路径长度各三，故平方距离 $3+3-2=4$。展开 $g^{-1}h=b^{-2}a^{-1}ab^{-1}a=b^{-3}a$，约化长度确为四。

</div>

<div data-mb-solution="ch180-ex02-answer" data-mb-for="ch180-ex02">

**180.2 解。** 矩阵为
$$
\begin{pmatrix}1&s&s^2\\s&1&s\\s^2&s&1\end{pmatrix}.
$$
首阶顺序主子式为一，二阶为 $1-s^2$，三阶行列式展开得 $(1-s^2)^2$。当 $0<s<1$ 时三个都为正，Sylvester 判据给严格正定。$t=0$ 时 $s=1$，矩阵为秩一全一矩阵，仅半正定。

</div>

<div data-mb-solution="ch180-ex03-answer" data-mb-for="ch180-ex03">

**180.3 解。** 词长依次为 $0,1,3$，所以 $T_t(x)=2\lambda_e-e^{-t}\lambda_a+3e^{-3t}\lambda_{ab^2}$。只有单位群字有非零迹，因此 $\tau(T_t(x))=2$。正交性给 $\|T_t(x)\|_2^2=4+e^{-2t}+9e^{-6t}$。当 $t\to\infty$ 时 $T_t(x)$ 甚至算子范数收敛到 $2\lambda_e$，平方范数趋四，符合到标量的投影。

</div>

<div data-mb-solution="ch180-ex04-answer" data-mb-for="ch180-ex04">

**180.4 解。** 首字母有 $2r$ 种选择，随后每个字母只排除前一字母的逆，故长度 $n\ge1$ 的群字数为 $2r(2r-1)^{n-1}$。包含单位元，
$$
\operatorname{rank}Q_N=1+2r\frac{(2r-1)^N-1}{2r-2}.
$$
此式也适用于 $N=0$。由定理 180.4，误差为 $e^{-t(N+1)}$。只需整数 $N\ge0$ 且 $N+1\ge t^{-1}\log(1/\varepsilon)$，例如 $N=\lceil t^{-1}\log(1/\varepsilon)\rceil$。

</div>

<div data-mb-solution="ch180-ex05-answer" data-mb-for="ch180-ex05">

**180.5 解。** 取 $\xi_n=\lambda_{a_1^n}$，每个为迹平方空间单位向量，且 $\|S_t\xi_n\|_2=e^{-tn}\to0$。若有有界逆 $B$，便有 $1=\|\xi_n\|_2\le\|B\|\|S_t\xi_n\|_2\to0$，矛盾。所以无有界逆。强收敛只保证每个固定向量的逼近，不均匀控制随参数改变的向量；定理 180.4 事实上表明 $\|S_t-I\|=1$，故不能使用恒等附近的小算子范数扰动可逆原理。

</div>

## 第一百八十一章

<div data-mb-solution="ch181-ex01-answer" data-mb-for="ch181-ex01">

**181.1 解。** 正定矩阵为 $\begin{pmatrix}1&\varphi(g)\\\varphi(g^{-1})&1\end{pmatrix}$。由任意复向量的二次型为非负实数得矩阵 Hermite，故非对角项互为共轭。半正定矩阵行列式满足 $1-|\varphi(g)|^2\ge0$，即所求模长界。

</div>

<div data-mb-solution="ch181-ex02-answer" data-mb-for="ch181-ex02">

**181.2 解。** 由 (181.2) 位移平方为 $2(1-e^{-t\ell})$。对 $x\ge0$，由积分 $1-e^{-x}=\int_0^x e^{-s}ds\le x$，得到长度 $\ell\le L$ 时位移平方至多 $2tL$。若 $0<t<\varepsilon^2/(2L)$，则此上界小于 $\varepsilon^2$，取平方根即可。若 $L=0$，测试中仅可能有单位元素，位移本来就是零。

</div>

<div data-mb-solution="ch181-ex03-answer" data-mb-for="ch181-ex03">

**181.3 解。** 按定理 181.3 的轨道系数公式，所求为
$$
e^{-t|a^{-1}gb|}+e^{-t|gb|}.
$$
词长三角不等式给 $|g|\le |a|+|a^{-1}gb|+|b^{-1}|=2+|a^{-1}gb|$，也给 $|g|\le|gb|+1$，故绝对值至多 $(e^{2t}+e^t)e^{-t|g|}$。词长球有限，因而系数确实在 $c_0(F_2)$ 中。

</div>

<div data-mb-solution="ch181-ex04-answer" data-mb-for="ch181-ex04">

**181.4 解。** 向量 $\eta=(\eta_n)_n$ 属于 Hilbert 直和时要求 $\sum_n\|\eta_n\|^2<\infty$。对任意 $g$，$\pi(g)\eta=\eta$ 当且仅当逐个分量 $\pi_n(g)\eta_n=\eta_n$，由直和相等的坐标定义得。对所有 $g$ 取交集，所以 $\eta$ 不变当且仅当每个 $\eta_n$ 属于对应不变子空间；平方可和条件不变，得所述直和。并不涉及近似不变或位移常数。

</div>

<div data-mb-solution="ch181-ex05-answer" data-mb-for="ch181-ex05">

**181.5 解。** 群平均算子 $P=|G|^{-1}\sum_g\pi(g)$ 的像不变，因假设无非零不变向量，所以 $P=0$。将每项位移平方展开后平均，
$$
\frac1{|G|}\sum_g(2-2\operatorname{Re}\langle\eta,\pi(g)\eta\rangle)
=2-2\operatorname{Re}\langle\eta,P\eta\rangle=2.
$$
有限个非负数的最大值至少为平均值，故最大位移范数至少为 $\sqrt2$。取测试集 $G$、阈值 $\sqrt2$ 可用于 (181.3)；若群为平凡群，无无不变向量的非零表示，单位向量条件为空，结论也成立。

</div>

## 第一百八十二章

<div data-mb-solution="ch182-ex01-answer" data-mb-for="ch182-ex01">

**182.1 解。** 仅单位群字、$a$ 与 $a^{-2}$ 属于 $H$。特别地 $aba^{-1}$ 的约化字含 $b$，不在 $H$。因此 $E_A(x)=1+2\lambda_a+4\lambda_{a^{-2}}$。误差是 $-3\lambda_{b^2}+\lambda_{aba^{-1}}$，两项基向量不同且正交，所以平方范数的平方为 $9+1=10$。

</div>

<div data-mb-solution="ch182-ex02-answer" data-mb-for="ch182-ex02">

**182.2 解。** 共轭得到 $a^2 b^{-1}a^m b a^{-2}$，因为内部 $a^{-3}a^ma^3=a^m$。当 $m\ne0$ 时，各连接处均无消去，所以两处 $b^{\pm1}$ 保留，不是纯 $a$ 幂，故不属于 $H$。

</div>

<div data-mb-solution="ch182-ex03-answer" data-mb-for="ch182-ex03">

**182.3 解。** 与 $\lambda_a$ 交换意味着 Fourier 系数沿 $a$ 的共轭轨道恒定。对 $H$ 外群字，其轨道无限；若系数非零，就有无限多个非零系数，与有限支撑矛盾。所以支撑包含于 $H$，因而是有限个正负整数幂 $\lambda_a^n$ 的线性组合。一般有界元素的支撑可以无限，不能仅用这一反证；但系数平方可和，沿无限轨道的同一非零系数仍会造成平方和发散，故结论推广。

</div>

<div data-mb-solution="ch182-ex04-answer" data-mb-for="ch182-ex04">

**182.4 解。** $G$ 交换，故任意外部 $g$ 都有 $gHg^{-1}=H$，其与 $H$ 的交即非平凡的 $H$，不 malnormal。群 von Neumann 代数 $L(G)$ 本身为交换代数，所以 $A'\cap L(G)=L(G)$。其中 $\lambda_{(0,1)}$ 与 $A$ 全部元素交换，却因其唯一非零 Fourier 系数的指标不属于 $H$ 而不在 $A$，所以 $A$ 不是 MASA。

</div>

<div data-mb-solution="ch182-ex05-answer" data-mb-for="ch182-ex05">

**182.5 解。** $u_n$ 为酉元，$u_n\delta_e=\delta_{a^n}$，向量范数为一；迹归一给 $\|u_n\|_2^2=\tau(u_n^*u_n)=1$。若强收敛到零，则作用在固定向量 $\delta_e$ 的范数须趋零，已矛盾。若平方范数收敛到零，也应有 $\|u_n\|_2\to0$，同样不成立。命题 182.7 说明较弱的弱算子收敛却成立。

</div>

## 第一百八十三章

<div data-mb-solution="ch183-ex01-answer" data-mb-for="ch183-ex01">

**183.1 解。** $b a^m a^{-2}b^{-1}=b a^{m-2}b^{-1}$。仅 $m=2$ 时中间幂消去，结果为 $e\in H$；任何其他 $m$ 都有两个不可消去的 $b^{\pm1}$，不属于 $H$。因此期望为 $\mathbf1_{\{m=2\}}1$。

</div>

<div data-mb-solution="ch183-ex02-answer" data-mb-for="ch183-ex02">

**183.2 解。** 展开四项：$b a^m b,\ b a^m b^{-1},\ b^{-1}a^m b,\ b^{-1}a^m b^{-1}$。当 $m\ne0$ 都为含 $b^{\pm1}$ 的约化字；当 $m=0$ 时中间两项为单位，外侧两项分别为 $b^2,b^{-2}$。所以按 (182.1)，只有中间两项各给 $c_0 1$，得到 $E_A(xvy)=2c_0 1$。当 $v_n$ 弱算子趋零时 $c_{n,0}=\langle\delta_e,v_n\delta_e\rangle\to0$，故所求平方范数 $2|c_{n,0}|$ 趋零。

</div>

<div data-mb-solution="ch183-ex03-answer" data-mb-for="ch183-ex03">

**183.3 解。** $E_A$ 在迹平方空间中是正交投影，因此 $\|w\|_2^2=\|E_A(w)\|_2^2+\|w-E_A(w)\|_2^2$。等号条件正是最后平方范数为零，忠实迹使 $w=E_A(w)\in A$。反向，$A$ 中元素由期望固定，显然是等号。定理 183.4 利用酉正规化元使条件期望后的乘积仍有单位平方范数，迫使 $\|E_A(w)\|_2=1=\|w\|_2$，这便判定 $w$ 实际位于 $A$。

</div>

<div data-mb-solution="ch183-ex04-answer" data-mb-for="ch183-ex04">

**183.4 解。** 取 $w=e_{21}+e_{32}+e_{13}$，它循环送基向量 $e_1\to e_2\to e_3\to e_1$，因而为酉矩阵。共轭将三个坐标投影按同一循环置换，故正规化对角代数，但其非零项均在非对角位置。对角期望删除非对角项，得到 $E_D(w)=0$。

</div>

<div data-mb-solution="ch183-ex05-answer" data-mb-for="ch183-ex05">

**183.5 解。** 取 $x=\lambda_{(0,1)}$、$y=\lambda_{(0,-1)}$，其指标都不在 $H$，故 $E_A(x)=E_A(y)=0$。群交换性给 $xu_ny=u_n$，期望固定它，所以平方范数为一。对于基向量 $\delta_p,\delta_q$，$u_n$ 的矩阵系数只在 $p-q=(n,0)$ 时为一，因而至多一个 $n$ 非零；有限支撑逼近和酉范数界推广到所有向量，故弱算子趋零。这精确违反混合条件 (183.1)。

</div>

## 第一百八十四章

<div data-mb-solution="ch184-ex01-answer" data-mb-for="ch184-ex01">

**184.1 解。** 拼接 $aba^{-1}ab^{-1}a$，先消去 $a^{-1}a$，再消去 $bb^{-1}$，剩余 $aa$ 已约化，故 $k=2$。$v=ab^{-1}$ 为 $h$ 的长度二前缀；于是 $u=a$、$w=a$，而 $v^{-1}=ba^{-1}$，确有 $g=uv^{-1}$、$h=vw$、$gh=uw=a^2$。

</div>

<div data-mb-solution="ch184-ex02-answer" data-mb-for="ch184-ex02">

**184.2 解。** $\lambda(f)=c\lambda_g$，群酉元的算子范数为一，故 $\|\lambda(f)\|=|c|=\|f\|_2$。所以 (184.3) 的下界始终取等；上界在 $n=0$ 或 $c=0$ 时取等，而 $n>0,c\ne0$ 时严格更大，显示统一上界对单点支撑并不尖锐。

</div>

<div data-mb-solution="ch184-ex03-answer" data-mb-for="ch184-ex03">

**184.3 解。** 第一组仅有群字 $a$ 左乘，$a\cdot e=a$ 没有消去，$a\cdot a^{-1}=e$ 有一对消去，故 $C_0=\delta_a$、$C_1=\delta_e$，此时确实正交。第二组的四个乘积为 $a\cdot e=a$、$a^{-1}\cdot e=a^{-1}$、$a\cdot a^2=a^3$，三项无消去；$a^{-1}\cdot a^2=a$ 有一对消去。于是
$$
C_0=\delta_a+\delta_{a^{-1}}+\delta_{a^3},\qquad C_1=\delta_a .
$$
它们的内积为一，不正交。

</div>

<div data-mb-solution="ch184-ex04-answer" data-mb-for="ch184-ex04">

**184.4 解。** 球壳基数 $|S_4|=6\cdot5^3=750$。粗略 $\ell^1$ 界给因子 $\sqrt{750}=5\sqrt{30}$，约 $27.39$；Haagerup 给 $4+1=5$，显著更小。随长度继续增加，前一因子指数增大，后一仅线性增大。

</div>

<div data-mb-solution="ch184-ex05-answer" data-mb-for="ch184-ex05">

**184.5 解。** 平方系数为 $1^2+2^2+3^2+4^2=30$，与 $4\cdot5\cdot9/6=30$ 一致。直接球壳和为 $1\cdot1+2\cdot2+3\cdot0+4\cdot3=17$；总平方范数为 $\sqrt{1^2+2^2+0^2+3^2}=\sqrt{14}$，故球上界为 $\sqrt{30}\sqrt{14}=\sqrt{420}>17$，由 Cauchy–Schwarz 放宽，仍正确。

</div>

## 第一百八十五章

<div data-mb-solution="ch185-ex01-answer" data-mb-for="ch185-ex01">

**185.1 解。** $C_2^2=\sum_{k=1}^\infty k^{-2}$。对递减函数 $x^{-2}$，$\sum_{k=2}^\infty k^{-2}\le\int_1^\infty x^{-2}dx=1$，加首项得 $C_2^2\le2$。而 $s=3/2$ 时级数变为 $\sum_{k=1}^\infty 1/k$，发散，因此该论证无法得到有限统一常数；不能仅凭此断定临界估计本身的真假。

</div>

<div data-mb-solution="ch185-ex02-answer" data-mb-for="ch185-ex02">

**185.2 解。** 词长 $|a^n|=n$，故 $\|f\|_{2,2}^2=\sum_{n=0}^\infty (n+1)^4(n+1)^{-6}=\sum_{k=1}^\infty k^{-2}<\infty$，即 $f\in H^2$。截断尾平方范数为 $\sum_{k=N+2}^\infty k^{-2}\le\int_{N+1}^\infty x^{-2}dx=1/(N+1)$。结合 (185.2) 和 $C_2\le\sqrt2$，
$$
\|\lambda(f)-\lambda(f_{\le N})\|\le\sqrt{\frac2{N+1}}.
$$

</div>

<div data-mb-solution="ch185-ex03-answer" data-mb-for="ch185-ex03">

**185.3 解。** $J(f*h)(x)=\sum_g f(g)h(g^{-1}x^{-1})$。在 $(Jh)*(Jf)(x)$ 的公式中，逐项为 $h(k^{-1})f(x^{-1}k)$。令 $k=xg$，得到 $h(g^{-1}x^{-1})f(g)$，与前式相同（标量乘法交换）。$J$ 只是对群指标取逆的线性坐标置换，没有复共轭；只有卷积代数的星对合才额外共轭系数。

</div>

<div data-mb-solution="ch185-ex04-answer" data-mb-for="ch185-ex04">

**185.4 解。** $f*h=cd\delta_{gk}$，故 $\|f*h\|_{2,s}=|cd|(1+|gk|)^s$。由 $1+|gk|\le1+|g|+|k|\le(1+|g|)(1+|k|)$，当 $s\ge0$ 有
$$
\|f*h\|_{2,s}\le |c|(1+|g|)^s\,|d|(1+|k|)^s=\|f\|_{2,s}\|h\|_{2,s}.
$$
对于单点支撑，可以直接取常数一；一般 (185.4) 则必须控制所有卷积项相加。

</div>

<div data-mb-solution="ch185-ex05-answer" data-mb-for="ch185-ex05">

**185.5 解。** 对任意整数 $m\ge2$，
$$
\|f\|_{2,m}^2=1+2\sum_{n=1}^\infty e^{-2n}(n+1)^{2m}.
$$
后项相邻项比值趋 $e^{-2}<1$，由比值判别级数收敛。所以 $f$ 属全部 $H^m$，即 $\mathcal S(G)$。截断误差在第 $m$ 个平方范数中的平方恰是该级数的尾，随 $N$ 趋零；对所有固定 $m$ 使用同一词长截断序列即可得到共同拓扑收敛。取 $m=2$ 再由 (185.2)，得群代数中的算子范数误差也趋零。

</div>

## 第一百八十六章

<div data-mb-solution="ch186-ex01-answer" data-mb-for="ch186-ex01">

**186.1 解。** 当 $r=2$，$d=4,q=3$，$\|T\|=2\sqrt3$、$\|P\|=\sqrt3/2$；当 $r=3$，$d=6,q=5$，$\|T\|=2\sqrt5$、$\|P\|=\sqrt5/3$。比较平方 $3/4>5/9$，前者的归一化平方空间算子范数较大，后者的未归一化邻接范数较大。归一化因子区别不能忽略。

</div>

<div data-mb-solution="ch186-ex02-answer" data-mb-for="ch186-ex02">

**186.2 解。** 对 $d=4,q=3,N=3$，
$$
\|\xi_N\|_2^2=1+3\cdot4/3=5,\qquad
\langle\xi_N,T\xi_N\rangle=2\cdot3\cdot4/\sqrt3=8\sqrt3.
$$
故二次型商 $8\sqrt3/5$，严格小于极限 $2\sqrt3$，是其五分之四。

</div>

<div data-mb-solution="ch186-ex03-answer" data-mb-for="ch186-ex03">

**186.3 解。** 由 $Te_0=\sqrt d e_1$ 和 $Te_1=\sqrt d e_0+\sqrt q e_2$，得
$$
T^2e_0=d e_0+\sqrt{dq}\,e_2,\qquad
T^3e_0=(d+q)\sqrt d\,e_1+q\sqrt d\,e_3 .
$$
因此二阶矩为 $d$。又 $T$ 自伴，四阶矩等于 $\|T^2e_0\|_2^2=d^2+dq=d(2d-1)$。

</div>

<div data-mb-solution="ch186-ex04-answer" data-mb-for="ch186-ex04">

**186.4 解。** $U$ 在规范基上取实符号 $\pm1$，故 $U^*=U=U^{-1}$。每步邻接改变词长奇偶性，所以 $UTU\delta_g=(-1)^{|g|}\sum_s(-1)^{|sg|}\delta_{sg}=-T\delta_g$。两自伴算子酉等价，故 $\sigma(T)=\sigma(-T)=-\sigma(T)$。又 $Ue_0=e_0$，所以任意 $n$ 有 $\langle e_0,T^ne_0\rangle=(-1)^n\langle e_0,T^ne_0\rangle$；奇数时等于零。

</div>

<div data-mb-solution="ch186-ex05-answer" data-mb-for="ch186-ex05">

**186.5 解。** 两步返回路径只能先到某个邻居再回根，故数量为 $d$，概率 $p_2=d/d^2=1/d$。四步返回的词长序列为 $0,1,0,1,0$ 或 $0,1,2,1,0$。前者各次离根有 $d$ 种选择、回根唯一，得 $d^2$ 条；后者先出根有 $d$ 种，再向外有 $q$ 种，后两步逐次向父唯一，得 $dq$ 条。所以 $p_4=(d^2+dq)/d^4=(2d-1)/d^3$，与练习 186.3 的四阶矩除以 $d^4$ 一致。

</div>

## 第一百八十七章

<div data-mb-solution="ch187-ex01-answer" data-mb-for="ch187-ex01">

**187.1 解。** 在虚轴上由正确分支得
$$
h(iy)=\frac{i(y-\sqrt{y^2+4q})}{2q}
=\frac{-2i}{y+\sqrt{y^2+4q}} .
$$
分母严格正，故虚部为负。乘以 $y$ 后可写 $-2i/(1+\sqrt{1+4q/y^2})$，当 $y\to\infty$ 趋 $-i$，符合单位根向量 resolvent 的渐近。

</div>

<div data-mb-solution="ch187-ex02-answer" data-mb-for="ch187-ex02">

**187.2 解。** 当 $d=4,q=3$，支撑为 $[-2\sqrt3,2\sqrt3]$，内部密度
$$
\rho(x)=\frac2\pi\frac{\sqrt{12-x^2}}{16-x^2}.
$$
代入 $x=0$ 得 $\rho(0)=\sqrt3/(4\pi)$；两个端点根号为零而分母为 $16-12=4>0$，故端点密度零。在整个闭支撑上分母至少四，不会为零。

</div>

<div data-mb-solution="ch187-ex03-answer" data-mb-for="ch187-ex03">

**187.3 解。** $\nu$ 是 $\mu$ 沿 $x\mapsto t=x/d$ 的推前，所以密度为 $d\rho(dt)$。代入
$$
d\rho(dt)=\frac{1}{2\pi}\,\frac{\sqrt{4q-d^2t^2}}{1-t^2}
$$
在 $|t|\le2\sqrt q/d$ 上成立，区间外为零。该支撑严格包含在 $(-1,1)$，故分母不消失。

</div>

<div data-mb-solution="ch187-ex04-answer" data-mb-for="ch187-ex04">

**187.4 解。** 直接取虚部得
$$
-y\operatorname{Im}F(x+iy)=\int\frac{y^2}{(x-u)^2+y^2}\,d\sigma(u).
$$
被积函数在 $u=x$ 处恒一，在其他点趋零，且介于零和一之间。由有限测度下控制收敛得极限 $\sigma(\{x\})$。对 Kesten 情形，$F=G$ 且每个实轴点均有有限边界值，因此 $-y\operatorname{Im}G(x+iy)\to0$，故每个单点质量零；定理 187.4 的 Poisson 恢复还进一步排除了奇异连续部分。

</div>

<div data-mb-solution="ch187-ex05-answer" data-mb-for="ch187-ex05">

**187.5 解。** 对 $F_2$，$d=4,q=3$，前两项偶数矩为 $d=4$ 及 $d^2+dq=28$。所以 $p_2=4/4^2=1/4$、$p_4=28/4^4=7/64$。指数率 (187.6) 得
$$
\lim_{m\to\infty} p_{2m}^{1/m}=(2\sqrt3/4)^2=3/4.
$$
这一极限只给每两步计数的指数尺度，不意味着 $p_{2m}=(3/4)^m$；例如 $m=1$ 的实际值 $1/4$ 已不等于 $3/4$。

</div>

## 第一百八十八章

<div data-mb-solution="ch188-ex01-answer" data-mb-for="ch188-ex01">

**188.1 解。** 由 $d=q+1$，
$$
\begin{aligned}
p_2(x)&=x^2-q-1,\\
p_3(x)&=xp_2(x)-qp_1(x)=x^3-(2q+1)x,\\
p_4(x)&=xp_3(x)-qp_2(x)=x^4-(3q+1)x^2+q(q+1).
\end{aligned}
$$
$p_3$ 的最高次项 $x^3$ 的系数确为一。

</div>

<div data-mb-solution="ch188-ex02-answer" data-mb-for="ch188-ex02">

**188.2 解。** $q=3,d=4$。由 (188.3)，依次为 $2\sqrt3$、$3(3-1/3)=8$、$3\sqrt3(4-2/3)=10\sqrt3$。迹平方范数依次为 $\sqrt4=2,\sqrt{12}=2\sqrt3,\sqrt{36}=6$；故 Haagerup 上界依次为 $4,6\sqrt3,24$。三者均大于对应迹平方范数，而精确算子范数均严格小于对应 Haagerup 上界。

</div>

<div data-mb-solution="ch188-ex03-answer" data-mb-for="ch188-ex03">

**188.3 解。** $\int (x^2-d)\,d\mu=0$，归一化给 $\int x^2\,d\mu=d$。又 $|S_2|=dq$，故
$$
dq=\int(x^4-2d x^2+d^2)\,d\mu=\int x^4\,d\mu-d^2 ,
$$
得 $\int x^4\,d\mu=d^2+dq$，恰与第 186 章的径向递推一致。

</div>

<div data-mb-solution="ch188-ex04-answer" data-mb-for="ch188-ex04">

**188.4 解。** 第零层系数为二。第一层总系数 $1+3=4$，平均为 $4/|S_1|=1$；第二层总系数 $-1$，平均 $-1/12$。所以 $E_{\rm rad}(x)=2R_0+R_1-R_2/12$。群基正交给 $\|x\|_2^2=4+1+9+1=15$，而期望的平方范数为 $4+4+12/144=97/12$。正交投影的勾股关系得到误差平方 $15-97/12=83/12$。

</div>

<div data-mb-solution="ch188-ex05-answer" data-mb-for="ch188-ex05">

**188.5 解。** 由定理 188.3 的比值式，
$$
\frac1n\frac{\|R_n\|}{\|R_n\|_2}
=\sqrt{\frac qd}\left(1+\frac1n-\frac{1-1/n}q\right)
\longrightarrow \sqrt{\frac qd}(1-1/q)=\frac{q-1}{\sqrt{qd}}.
$$
对固定 $q>1$ 此极限严格正。若存在所述统一因子 $a_n=o(n)$，应用于 $f=\mathbf1_{S_n}$ 便得 $\|R_n\|/(n\|R_n\|_2)\le a_n/n\to0$，与正极限矛盾。

</div>

## 第一百八十九章

<div data-mb-solution="ch189-ex01-answer" data-mb-for="ch189-ex01">

**189.1 解。** 对 $F_2$，$d=4,q=3$，常数 $dq/(\sqrt\pi(q-1)^2)=3/\sqrt\pi$，且 $\rho^2=4q/d^2=3/4$，故 $p_{2m}\sim(3/\sqrt\pi)m^{-3/2}(3/4)^m$。对 $F_3$，$d=6,q=5$，常数 $30/(16\sqrt\pi)=15/(8\sqrt\pi)$，且 $\rho^2=20/36=5/9$，故 $p_{2m}\sim(15/(8\sqrt\pi))m^{-3/2}(5/9)^m$。

</div>

<div data-mb-solution="ch189-ex02-answer" data-mb-for="ch189-ex02">

**189.2 解。** 积分 $\int_0^1(1-y)^m\,dy=1/(m+1)$，乘 $m^{\alpha+1}=m$ 后趋于一。右边 $a(0)\Gamma(1)=\int_0^\infty e^{-u}du=1$，与引理一致。

</div>

<div data-mb-solution="ch189-ex03-answer" data-mb-for="ch189-ex03">

**189.3 解。** 长度六的非负词长回零路径共有五种起伏：用 $U$ 表向外、$D$ 表向内，分别为 $UDUDUD$、$UDUUDD$、$UUDDUD$、$UUDUDD$、$UUUDDD$。每个向内步唯一，从根向外有 $d$ 种、正层向外有 $q$ 种。因此五项计数分别为 $d^3,d^2q,d^2q,dq^2,dq^2$，总和 $c_6=d^3+2d^2q+2dq^2$。在 $F_2$ 为 $64+96+72=232$，故 $p_6=232/4^6=29/512$。

</div>

<div data-mb-solution="ch189-ex04-answer" data-mb-for="ch189-ex04">

**189.4 解。** 写 $p_{2m}=C m^{-3/2}\rho^{2m}(1+\varepsilon_m)$，其中 $C>0$、$\varepsilon_m\to0$。则
$$
\frac{p_{2m+2}}{p_{2m}}
=\rho^2\left(\frac{m}{m+1}\right)^{3/2}\frac{1+\varepsilon_{m+1}}{1+\varepsilon_m}\to\rho^2.
$$
具体数值 $C$ 相消，只须存在同一个有限正的首项系数；该推理使用首项等价，而不是仅从指数根极限直接推出相邻比值。

</div>

<div data-mb-solution="ch189-ex05-answer" data-mb-for="ch189-ex05">

**189.5 解。** 对 $|x|<2$，方程 $x=2\cos\theta$ 在 $[0,2\pi)$ 有两个逆像，每处 $|dx/d\theta|=2|\sin\theta|=\sqrt{4-x^2}$。由变量替换，两支叠加密度为 $1/(\pi\sqrt{4-x^2})$，区间外零。靠端点 $x=2$ 时 $4-x^2=(2-x)(2+x)$，密度正比于 $(2-x)^{-1/2}$；折叠偶数矩并置 $y=1-(x/2)^2$ 后，端点指数为 $\alpha=-1/2$，引理给 $m^{-(\alpha+1)}=m^{-1/2}$。两步返回靠两种序列 $(+,-),(-,+)$，概率 $2/4=1/2$；亦由对角度积分 $P$ 的二阶矩 $\int_0^{2\pi}\cos^2\theta\,d\theta/(2\pi)=1/2$ 验证。

</div>

## 第一百九十章

<div data-mb-solution="ch190-ex01-answer" data-mb-for="ch190-ex01">

**190.1 解。** 在 $H=\ell^2(X)$ 内取 $\eta_p=\delta_p,\xi_q=\delta_q$，则 $\langle\eta_p,\xi_q\rangle=\mathbf1_{\{p=q\}}$，各为单位向量。命题 190.1 中 $W=V$ 是等距映射，Schur 乘子为 $V^*(T\otimes I)V$，故完全正含幺、完全有界范数至多一。因单位固定，第一阶算子范数至少为一，所以完全有界范数恰一。

</div>

<div data-mb-solution="ch190-ex02-answer" data-mb-for="ch190-ex02">

**190.2 解。** 根深度零，$K_{11}(p,q)=0$，因向上走一步未定义；$K_{00}(p,q)=1$，因为两个根相等。加深度限制后 $L_{11}(p,q)=0$，故 $D_{11}=0-0=0$，正确反映最近共同祖先离两顶点皆零步。若直接减去 $K_{00}$，则结果为 $-1$，已不是事件指示核。

</div>

<div data-mb-solution="ch190-ex03-answer" data-mb-for="ch190-ex03">

**190.3 解。** 右 Cayley 树路径按字母从左到右展开，两个字 $abb$ 与 $abA$ 公共最长前缀为 $ab$，故最近共同祖先是 $ab$。两者与该祖先各距一步，所以 $i=j=1$、树距离 $n=2$。由唯一最近共同祖先的分片，只有 $D_{11}(p,q)=1$，而 $D_{02},D_{20}$ 在这一顶点对上为零。

</div>

<div data-mb-solution="ch190-ex04-answer" data-mb-for="ch190-ex04">

**190.4 解。** 各词长分别 $0,1,2,3$，故对应投影值为 $2\lambda_e,\lambda_a,-3\lambda_{ab},4\lambda_{a^{-1}b^2}$，迹平方范数依次为 $2,1,3,4$。每个球壳的平方空间正交投影范数均为一，而 (190.3) 给出的完全有界范数上界依次为 $1,2,4,6$。上界并不表示这些具体向量的平方范数或算子范数必然被放大相应倍数。

</div>

<div data-mb-solution="ch190-ex05-answer" data-mb-for="ch190-ex05">

**190.5 解。** 距离二有祖先距离组合 $(0,2),(1,1),(2,0)$。故
$$
F_2=D_{02}+D_{11}+D_{20}=K_{02}+K_{11}-L_{11}+K_{20}.
$$
每个 Schur 乘子的完全有界范数至多一，三角不等式给总上界四，正好等于 $2n$ 在 $n=2$ 时的值。

</div>

## 第一百九十一章

<div data-mb-solution="ch191-ex01-answer" data-mb-for="ch191-ex01">

**191.1 解。** 此时 $r_t=1/2$，故
$$
2(1/2)^7\frac{7-6/2}{(1-1/2)^2}
=\frac1{64}\frac4{1/4}=\frac14 .
$$
这给误差完全有界范数至多 $1/4$，因此 $\|\widehat S_{t,6}\|_{\rm cb}\le1+1/4=5/4$。

</div>

<div data-mb-solution="ch191-ex02-answer" data-mb-for="ch191-ex02">

**191.2 解。** 由于 $N_j\ge j\ge1$，单位和生成元都在球内，所以 $\varphi_j(e)=1/(1+1/j)$、$\varphi_j(a)=e^{-1/j}/(1+1/j)$，两者均趋一。若 $|g|>N_j$，则系数为零，$\Phi_j(\lambda_g)=0$；误差为 $-\lambda_g$，算子范数恰为一。

</div>

<div data-mb-solution="ch191-ex03-answer" data-mb-for="ch191-ex03">

**191.3 解。** 词长零有一个群字；词长 $n\ge1$ 有 $2r(2r-1)^{n-1}$ 个，故球中的数量为
$$
1+\frac{2r((2r-1)^N-1)}{2r-2}.
$$
群酉元在线性上独立（迹平方正交），所以线性张成维数即此数量。$\Phi_j$ 的输出始终在相应球内张成，而且每个 $|g|\le N_j$ 的系数 $\varphi_j(g)>0$，故相应 $\lambda_g$ 可由乘以倒数倍的输入 $\lambda_g$ 得到。像恰为整个球内张成，秩等于上述维数。

</div>

<div data-mb-solution="ch191-ex04-answer" data-mb-for="ch191-ex04">

**191.4 解。** 三顶点的核矩阵为
$$
K=\begin{pmatrix}1&s&0\\s&1&s\\0&s&1\end{pmatrix}.
$$
其特征值为 $1,1+\sqrt2s,1-\sqrt2s$，由直接特征多项式或对称三对角矩阵计算可得；假设最后一项为负，故非半正定。全一矩阵为半正定，视为三顶点坐标上支撑的有限秩正算子，Schur 乘以该核恰得到 $K$，非正，故该 Schur 乘子不正。

再设 $g_1=e,g_2=a,g_3=a^2$。矩阵 $[\lambda_{g_i^{-1}g_j}]_{i,j}$ 是行向量 $(\lambda_{g_1},\lambda_{g_2},\lambda_{g_3})$ 的 Gram 矩阵，为正。若相应 Fourier 乘子完全正，其逐项像 $[\psi_{t,1}(g_i^{-1}g_j)\lambda_{g_i^{-1}g_j}]$ 也应为正。以对角酉矩阵 $\operatorname{diag}(\lambda_{g_1},\lambda_{g_2},\lambda_{g_3})$ 作共轭，便得到标量核矩阵 $[\psi_{t,1}(g_i^{-1}g_j)]$ 张量单位。因选取的群字是同一循环子群中的幂，该标量矩阵正是上面的 $K$，不为正，矛盾。故 Fourier 乘子不是完全正映射。

</div>

<div data-mb-solution="ch191-ex05-answer" data-mb-for="ch191-ex05">

**191.5 解。** 取 $g_j=a^{N_j+1}$，其长度严格超出截断球，$\|\lambda_{g_j}\|=1$ 且 $\Phi_j(\lambda_{g_j})=0$。所以定义中的映射范数满足
$$
\|\Phi_j-\operatorname{id}\|
\ge\|(\Phi_j-\operatorname{id})(\lambda_{g_j})\|=1.
$$
CMAP 要求对每个固定元素 $x$ 的像趋近 $x$，而这里用来测量映射范数的单位元 $\lambda_{g_j}$ 随 $j$ 改变，不能由逐点收敛得到统一控制。两结论不冲突。

</div>

## 第一百九十二章

<div data-mb-solution="ch192-ex01-answer" data-mb-for="ch192-ex01">

**192.1 解。** 两个长度 $N$ 的整数区间的交集大小为 $\max(N-|x-y|,0)$，所以
$$
K_N(x,y)=\max(1-|x-y|/N,0).
$$
若交集非空，必有 $|x-y|\le N-1$，甚至比一般界 $2(N-1)$ 更小。又 $1-K_N(x,y)=\min(|x-y|/N,1)\le|x-y|/N$，与 (192.3) 一致。

</div>

<div data-mb-solution="ch192-ex02-answer" data-mb-for="ch192-ex02">

**192.2 解。** 由 (192.2)，距离不超过五时平方距离至多 $10/N$。要严格小于 $(1/4)^2=1/16$，取 $N>160$，例如 $N=161$。支撑半径为 $N-1=160$，此时平方范数变化界 $10/161<1/16$，满足严格阈值。

</div>

<div data-mb-solution="ch192-ex03-answer" data-mb-for="ch192-ex03">

**192.3 解。** $F_2$ 的第 $n\ge1$ 层顶点数为 $4\cdot3^{n-1}$，且任意中心的球同样大。因此 $D_0=1,D_1=5,D_2=17,D_3=53$。定理 192.6 的界为 $D_R R\|A\|/N=53\cdot3\cdot2/300=53/50=1.06$。此上界不是精确误差，只是统一稀疏矩阵控制。

</div>

<div data-mb-solution="ch192-ex04-answer" data-mb-for="ch192-ex04">

**192.4 解。** $D_f$ 的矩阵项为 $f(x)$ 当 $x=y$，其他为零。逐项乘核后，对角项乘以 $K(x,x)=1$，非对角仍为零，故 $M_K(D_f)=D_f$。无限 $X$ 的对角代数包含无限个线性独立的单点坐标投影，因而无限维；乘子的像含整个对角代数，不可能为有限秩。

</div>

<div data-mb-solution="ch192-ex05-answer" data-mb-for="ch192-ex05">

**192.5 解。** 若 $d(x,z)>R+S$，由三角不等式不存在 $y$ 同时满足 $d(x,y)\le R$ 和 $d(y,z)\le S$。所以 $(AB)_{x,z}=\sum_y A_{x,y}B_{y,z}$ 的每个乘积项都为零，矩阵项为零。这里矩阵行列有限支撑由有界几何保证，也可用通常有界算子乘积的矩阵公式。得传播至多 $R+S$；实际传播更小完全允许，不破坏上界。

</div>

## 第一百九十三章

<div data-mb-solution="ch193-ex01-answer" data-mb-for="ch193-ex01">

**193.1 解。** $B(z,0)=\{z\}$，所以 $H_z=\mathbb C\delta_z$，局部块代数为 $\mathbb C$，$\mathcal B_0=\ell^\infty(X)$。压缩 $\alpha(A)=(A_{z,z})_{z\in X}$。由于 $\xi_x(z)=\mathbf1_{\{x=z\}}$，重建 $\beta((b_z))$ 为对角乘法算子 $D_b$。故 $\beta\alpha(A)$ 恰为保留对角项、删除非对角项的期望，与对应 Gram 核 $\mathbf1_{\{x=y\}}$ 的 Schur 乘子一致。

</div>

<div data-mb-solution="ch193-ex02-answer" data-mb-for="ch193-ex02">

**193.2 解。** 半径二的球大小为 $1+4+12=17$，故局部矩阵统一阶数上界为十七。定理 193.1 给输出传播至多 $2S=4$。如果 $d(x,y)=5$，不存在任何 $z$ 同时距两者不超过二，否则三角不等式给 $5\le4$ 矛盾。重建矩阵公式的和因而为空，矩阵项为零。

</div>

<div data-mb-solution="ch193-ex03-answer" data-mb-for="ch193-ex03">

**193.3 解。** 取代表坐标 $1,2,\ldots,20$。对 $n\le20$ 保留原坐标作为自己的代表；对 $n>20$，若 $n$ 偶数用代表 $20$，若 $n$ 奇数用代表 $19$。令 $u$ 取这二十个坐标，值域为 $E=M_2^{\oplus20}$；$v$ 按上述规则复制代表块。它们逐块进行且保持乘法、对合及单位，因此为含幺星同态。首二十项重建精确，之后第二个对角项的符号完全一致，而第一个对角项误差至多 $1/19<1/10$，所以整体上确界范数误差小于 $1/10$。$E$ 为有限维（矩阵总阶数可通过 $40\times40$ 的分块对角嵌入实现）。

</div>

<div data-mb-solution="ch193-ex04-answer" data-mb-for="ch193-ex04">

**193.4 解。** 右边显然包含于左侧。对左侧任意元素 $x$，取 $I$ 的收缩逼近单位 $(e_\lambda)$。因 $x\in B\otimes_{\min}I$，有限张量逼近给 $x(1_B\otimes e_\lambda)\to x$。又 $x\in A\otimes_{\min}D$ 且 $A,B$ 单位相同，因而每个乘积属于 $A\otimes_{\min}I$。其在最小张量积内等距嵌入且闭，故极限 $x$ 也属于该子空间。证明仅使用最小张量积包含性和理想逼近单位，不用 $B$ 的正合性；后者只在从商映射核推出 $x\in B\otimes_{\min}I$ 的一步需要。

</div>

<div data-mb-solution="ch193-ex05-answer" data-mb-for="ch193-ex05">

**193.5 解。** 左 Cayley 度量的非零矩阵位置 $p=gq$ 均满足 $|p q^{-1}|=|g|$，且至少存在这样的非零矩阵项（如 $q=e$）。因此传播恰为 $|g|$。右 Cayley 度量在这些位置却给 $|p^{-1}q|=|q^{-1}g^{-1}q|$，即共轭字的长度，未必有界。在 $F_2$ 中取 $g=a,q=b^n$，则 $q^{-1}g^{-1}q=b^{-n}a^{-1}b^n$ 为长度 $2n+1$ 的约化字，趋于无穷。故同一个 $\lambda_a$ 在右 Cayley 度量下传播无界；正确的左、右作用约定不能混淆。

</div>

## 第一百九十四章

<div data-mb-solution="ch194-ex01-answer" data-mb-for="ch194-ex01">

**194.1 解。** 前缀 $ab$ 的下一个字母只排除 $b^{-1}$，所以允许 $a,a^{-1},b$。三个对应长度三前缀的柱集合不交，且每个都能用不断重复第三字母的方式无限延续，故均非空。每个柱由有限个坐标限制确定，为开闭集合；原柱正是它们的并。

</div>

<div data-mb-solution="ch194-ex02-answer" data-mb-for="ch194-ex02">

**194.2 解。** 拼接 $aab^{-1}\,ba^{-1}bbb\cdots$，先消去 $b^{-1}b$，再消去一个 $aa^{-1}$，剩下 $abbb\cdots$，连接处不再消去。所以 $c=2$、$g\omega=(a,b,b,b,\ldots)$。取 $v=ba^{-1}$ 为原边界前两字母，$u=a$，满足 $g=uv^{-1}$。于是移动的第 $2$ 个前缀 $g w_2(\omega)=a$，等于新边界的第 $1$ 个前缀 $w_1(g\omega)$，从此共同尾部一致。

</div>

<div data-mb-solution="ch194-ex03-answer" data-mb-for="ch194-ex03">

**194.3 解。** $g\omega=\omega$，故 $m_N(g\omega)$ 支撑为 $\{e,a,\ldots,a^{N-1}\}$。移动分布的支撑为 $\{a^k,a^{k+1},\ldots,a^{k+N-1}\}$。这些是两个长度 $N$ 的整数指数区间，交集大小 $\max(0,N-k)$，因此 $\ell^1$ 差为 $2\min(k,N)/N$，不超过 $2k/N$，且 $k\le N$ 时达到这个上界。

</div>

<div data-mb-solution="ch194-ex04-answer" data-mb-for="ch194-ex04">

**194.4 解。** 由 (194.2)，误差统一不超过 $2L/N$，取正整数 $N>2L/\varepsilon$ 即得严格小于 $\varepsilon$ 的界；若 $L=0$，所有测试元素均为单位，误差恒零，任意 $N\ge1$ 皆可。

</div>

<div data-mb-solution="ch194-ex05-answer" data-mb-for="ch194-ex05">

**194.5 解。** 单点空间具有唯一概率测度，且被任意群作用保持；所以若该作用拓扑可和，命题 194.5 便推出群可和。等价地，概率映射在单点只是一族群概率向量，近似等变就是近似左不变，按弱星极限得不变均值。自由群边界虽拓扑可和，但推论 194.6 说明不存在群不变概率测度，因此单点推论的关键假设不满足，绝无矛盾。

</div>

## 第一百九十五章

<div data-mb-solution="ch195-ex01-answer" data-mb-for="ch195-ex01">

**195.1 解。** 对 $g=a$，只有列 $j=e$ 时 $i=aj=a$ 落在 $F$ 内，此项为 $\gamma_{a^{-1}}(f)$；另一列 $j=a$ 给 $i=a^2$ 不在 $F$。所以
$$
\alpha_F(fu_a)=\begin{pmatrix}0&0\\\gamma_{a^{-1}}(f)&0\end{pmatrix}.
$$
对 $g=e$，非零项只在 $i=j$，故 $\alpha_F(f)=\operatorname{diag}(f,\gamma_{a^{-1}}(f))$。

</div>

<div data-mb-solution="ch195-ex02-answer" data-mb-for="ch195-ex02">

**195.2 解。** $b_e=b_a=1/\sqrt2$，其余为零，常数函数在所有 $\gamma_g$ 下不变。$k_g$ 每个非零求和项为 $1/2$，出现当且仅当 $i\in F\cap gF$，所以 $k_e=1$，$k_a=k_{a^{-1}}=1/2$，$k_b=0$（$\{b,ba\}$ 与 $F$ 不交）。由 (195.4)，$\beta_F\alpha_F(fu_b)=f k_bu_b=0$。

</div>

<div data-mb-solution="ch195-ex03-answer" data-mb-for="ch195-ex03">

**195.3 解。** 在 (194.2) 中将边界点取作 $g^{-1}x$，就得 $\sup_x\|m_N(x)-g\cdot m_N(g^{-1}x)\|_1\le2|g|/N$。由 (195.5)，$\|1-k_g\|\le |g|/N$。对有限 Fourier 和按三角不等式，
$$
\|\beta_F\alpha_F(x_0)-x_0\|
\le \frac1N\sum_{g\in E}|g|\,\|a_g\|.
$$
此界随 $N$ 趋零，且同一个 $N$ 可对有限个这样的和统一选取。

</div>

<div data-mb-solution="ch195-ex04-answer" data-mb-for="ch195-ex04">

**195.4 解。** 按 $L$ 个点分别评价，$M_n(C(X))$ 星同构于 $\bigoplus_{j=1}^LM_n$。令 $u$ 把这些矩阵作为对角块嵌入 $M_{nL}$，是含幺星同态；令 $v$ 对一个大矩阵取 $L$ 个相应的主对角块（每一坐标是压缩），为含幺完全正映射。显然 $vu$ 精确为恒等，因此该有限矩阵分解无需近似误差。

</div>

<div data-mb-solution="ch195-ex05-answer" data-mb-for="ch195-ex05">

**195.5 解。** $F_r$ 在紧可度量边界 $\partial F_r$ 上的作用由定理 194.4 确认拓扑可和，故定理 195.7 给 $C(\partial F_r)\rtimes_rF_r$ 为核代数。正规协变表示在 $\ell^2(F_r)\otimes H$ 上，而群酉元 $u_g=\lambda_g\otimes I_H$，所以任意群多项式的范数恰为 $\|\sum_g c_g\lambda_g\|$（$H$ 非零）。这正是缩减群 $C^*$ 范数，由闭包识别子代数为 $C_r^*(F_r)$，而不是对所有酉表示取上确界的最大群代数。第 177 章已证明该缩减群代数非核，故所需核代数包含非核子代数的例子成立。

</div>

## 第一百九十六章

<div data-mb-solution="ch196-ex01-answer" data-mb-for="ch196-ex01">

**196.1 解。** 顶点 $a$ 可指向除了 $a^{-1}$ 之外的三个顶点，即 $a,b,b^{-1}$。图有四个顶点、每个顶点三条出边，故总边数十二。从 $a$ 到 $a^{-1}$ 的直接边禁止，但可沿 $a\to b\to a^{-1}$ 两步到达，因 $b\ne a^{-1}$ 且 $a^{-1}\ne b^{-1}$。

</div>

<div data-mb-solution="ch196-ex02-answer" data-mb-for="ch196-ex02">

**196.2 解。** 由 (196.2)，$V_a=p_a u_a$、$V_{a^{-1}}^*=(1-p_a)u_a$，两者和恰为 $u_a$，是酉元。又 $V_a=u_a(1-p_{a^{-1}})$，而 $V_{a^{-1}}$ 的值域投影为 $p_{a^{-1}}$，所以 $(1-p_{a^{-1}})V_{a^{-1}}=0$，得 $V_aV_{a^{-1}}=0$；这对应禁止添加与后续首字母相消的字母。

</div>

<div data-mb-solution="ch196-ex03-answer" data-mb-for="ch196-ex03">

**196.3 解。** $w$ 为约化字，最后字母为 $a$。由 (196.3)，$V_w=u_{ab^{-1}a}(1-p_{a^{-1}})$，所以 $V_w^*V_w=1-p_{a^{-1}}$、$V_wV_w^*=p_{ab^{-1}a}$。前者是允许无消去添加整个 $w$ 的输入集合投影，后者为输出柱投影。

</div>

<div data-mb-solution="ch196-ex04-answer" data-mb-for="ch196-ex04">

**196.4 解。** 因 $b\ne a^{-1}$，由边算子定义 $U_{a,b}^*U_{a,b}=p_b$、$U_{a,b}U_{a,b}^*=p_{ab}$。同理另一边的值域为 $p_{aa}$。$[ab]$ 与 $[aa]$ 为不同的长度二柱，故两投影正交。计算 $U_{a,b}^*U_{a,a}=p_b V_a^*V_a p_a=p_b(1-p_{a^{-1}})p_a=0$，与值域正交一致。

</div>

<div data-mb-solution="ch196-ex05-answer" data-mb-for="ch196-ex05">

**196.5 解。** 取闭路 $c=(a,a)$ 为自环，取闭路 $d=(a,b)(b,a)$。两者都从 $a$ 出发回 $a$，第一边分别为 $(a,a)$、$(a,b)$，不同。沿闭路乘积的部分等距元均有初始投影 $p_a$、值域投影不超过 $p_a$，且两个值域分别不超过首边的 $p_{aa}$ 与 $p_{ab}$，因而正交。由部分等距元，两者各自与 $p_a$ Murray–von Neumann 等价。因此 $p_a$ 包含两个正交的与自身等价子投影，正是真无限定义。

</div>

## 第一百九十七章

<div data-mb-solution="ch197-ex01-answer" data-mb-for="ch197-ex01">

**197.1 解。** 在指定顺序中
$$
C=\begin{pmatrix}
1&0&1&1\\
0&1&1&1\\
1&1&1&0\\
1&1&0&1
\end{pmatrix},\quad
M=\begin{pmatrix}
0&0&-1&-1\\
0&0&-1&-1\\
-1&-1&0&0\\
-1&-1&0&0
\end{pmatrix}.
$$
核要求前两坐标和、后两坐标和各为零，所以基为 $(1,-1,0,0)$、$(0,0,1,-1)$。余核关系恰是 $e_a+e_{a^{-1}}=0$、$e_b+e_{b^{-1}}=0$，故自由基为 $e_a,e_b$ 的类，没有挠子。

</div>

<div data-mb-solution="ch197-ex02-answer" data-mb-for="ch197-ex02">

**197.2 解。** 当 $r=3$，有 $K_0=\mathbb Z^3\oplus\mathbb Z/2\mathbb Z$，$K_1=\mathbb Z^3$，单位类为 $(0,\overline1)$，阶二。第三对互逆投影类为 $[p_{a_3}]=(\epsilon_3,\overline0)$、$[p_{a_3^{-1}}]=(-\epsilon_3,\overline1)$；两者之和与单位类一致。

</div>

<div data-mb-solution="ch197-ex03-answer" data-mb-for="ch197-ex03">

**197.3 解。** $V_s$ 给 $p_s\sim1-p_{s^{-1}}$，故 $[p_s]+[p_{s^{-1}}]=[1_B]$。只对每对互逆字母取一次关系，求和得 $\sum_{s\in\mathcal D}[p_s]=r[1_B]$；左侧因首柱投影正交和为单位而等于 $[1_B]$。移项得 $(r-1)[1_B]=0$。这只说明单位类的阶整除 $r-1$（或为零类），不排除更小的整数杀掉它；要证明精确阶，需要如定理 197.3 构造到 $\mathbb Z/(r-1)\mathbb Z$ 的检测同态。

</div>

<div data-mb-solution="ch197-ex04-answer" data-mb-for="ch197-ex04">

**197.4 解。** 由核秩为 $r$ 而矩阵为 $2r$ 阶可知有理秩为 $r$，故 Smith 型恰有 $r$ 个非零正对角项及 $r$ 个零项。余核自由部分秩为 $r$，挠子部分仅一个循环因子 $\mathbb Z/(r-1)\mathbb Z$，故由不变量因子的唯一性，$r$ 个非零项依次为 $r-1$ 个一和最后一个 $r-1$（当 $r=2$ 时全为一）。具体 $r=2$ 的非零项是 $1,1$，后面两个零；$r=4$ 为 $1,1,1,3$，后面四个零。

</div>

<div data-mb-solution="ch197-ex05-answer" data-mb-for="ch197-ex05">

**197.5 解。** 当 $r=4$，$K_0=\mathbb Z^4\oplus\mathbb Z/3\mathbb Z$。由 (197.5)，第一和为 $((1,1,1,1),\overline0)$，第二和为 $((-1,-1,-1,-1),\overline4)=((-1,-1,-1,-1),\overline1)$。相加得 $((0,0,0,0),\overline1)$，与单位类一致。注意两个投影之和的 K 类在自由部分互为负向，并不涉及代数中投影的负值解释。

</div>

## 第一百九十八章

<div data-mb-solution="ch198-ex01-answer" data-mb-for="ch198-ex01">

**198.1 解。** $d=4,q=3$，故三个柱的质量分别为 $1/4,1/12,1/36$。$ab^{-1}$ 的下一字母不能为 $b$，允许 $a,a^{-1},b^{-1}$，各延续柱均为长度三，质量 $1/36$。总和 $3/36=1/12$，恰等于原长度二柱的质量。

</div>

<div data-mb-solution="ch198-ex02-answer" data-mb-for="ch198-ex02">

**198.2 解。** $g$ 长度三。与 $\omega_1$ 共享整个 $g$，所以 $c_1=3,b_1=3-6=-3$；与 $\omega_2$ 仅共享首字母 $a$，所以 $c_2=1,b_2=1$；与 $\omega_3$ 首字母不同，故 $c_3=0,b_3=3$。

</div>

<div data-mb-solution="ch198-ex03-answer" data-mb-for="ch198-ex03">

**198.3 解。** $ab$ 为 $\omega$ 的前缀，故 $b(ab,\omega)=2-4=-2$。$a$ 同样为前缀，故 $b(a,\omega)=-1$。$a^{-1}\omega=(b,b,\ldots)$，所以 $b(b,a^{-1}\omega)=-1$。相加 $-1-1=-2$ 与左边相等。

</div>

<div data-mb-solution="ch198-ex04-answer" data-mb-for="ch198-ex04">

**198.4 解。** 当 $c=0$ 时边界不以 $a$ 开始，质量 $3/4$，$b=2$、密度 $1/9$。当 $c=1$ 时属于 $[a]\setminus[ab]$，质量 $1/4-1/12=1/6$，$b=0$、密度一。当 $c=2$ 时属于 $[ab]$，质量 $1/12$，$b=-2$、密度九。三项积分和为 $(3/4)/9+1/6+9/12=1/12+2/12+9/12=1$。

</div>

<div data-mb-solution="ch198-ex05-answer" data-mb-for="ch198-ex05">

**198.5 解。** 取 $h=g^{-1}$，余循环给 $b(g,\omega)+b(g^{-1},g^{-1}\omega)=0$，故 $D_{g^{-1}}(g^{-1}\omega)=q^{-b(g^{-1},g^{-1}\omega)}=D_g(\omega)^{-1}$。但一般边界点必须作相应变换。例如 $g=a$、$\omega=(b,b,\ldots)$，不以 $a$ 或 $a^{-1}$ 起始，于是 $D_a(\omega)=1/3$、$D_{a^{-1}}(\omega)=1/3$，这不等于 $D_a(\omega)^{-1}=3$。故不能删去边界点的变换。

</div>

## 第一百九十九章

<div data-mb-solution="ch199-ex01-answer" data-mb-for="ch199-ex01">

**199.1 解。** $a$ 对应 $b(a,\omega)=-1$ 在 $[a]$ 上，其他位置为 $1$。所以 $\alpha_{\pi/2}(u_a)=(i p_a-i(1-p_a))u_a=i(2p_a-1)u_a$。复参数代入 (199.2) 时得到 $\alpha_{i\log3}(u_a)=(p_a/3+3(1-p_a))u_a$。

</div>

<div data-mb-solution="ch199-ex02-answer" data-mb-for="ch199-ex02">

**199.2 解。** $F_2$ 对应 $d=4,q=3$，临界逆温 $\log3$、首字母权重 $1/4$、长度三柱权重 $1/(4\cdot3^2)=1/36$。$F_4$ 对应 $d=8,q=7$，临界逆温 $\log7$、首字母权重 $1/8$、长度三柱权重 $1/(8\cdot7^2)=1/392$。

</div>

<div data-mb-solution="ch199-ex03-answer" data-mb-for="ch199-ex03">

**199.3 解。** 两路径均长二，终点为 $a$，故图 KMS 公式给 $\phi(S_\lambda S_\lambda^*)=q^{-2}/d=1/36$。路径不同，非对角值为零。具体 $S_\lambda=u_{ab}p_a$、$S_\kappa=u_{bb}p_a$，故其配对的群 Fourier 指标是 $(ab)(bb)^{-1}=ab^{-1}\ne e$，由 (199.5) 得 $\phi(S_\lambda S_\kappa^*)=0$。

</div>

<div data-mb-solution="ch199-ex04-answer" data-mb-for="ch199-ex04">

**199.4 解。** $xy=u_a u_a^*p_a=p_a$，所以左边为 $1/4$。根据练习 199.1，
$$
y\alpha_{i\log3}(x)=u_a^*p_a\big(p_a/3+3(1-p_a)\big)u_a
=\tfrac13 u_a^*p_a u_a=\tfrac13(1-p_{a^{-1}}).
$$
其态值为 $\tfrac13(1-1/4)=1/4$，核对一致。

</div>

<div data-mb-solution="ch199-ex05-answer" data-mb-for="ch199-ex05">

**199.5 解。** $V_aV_a^*=p_a$、$V_a^*V_a=1-p_{a^{-1}}$，故两态值依次为 $1/4$、$3/4$，不相等，因此态不是迹。另一方面它对所有群酉元的值为单位字处一、其他字零，由群多项式稠密性推出限制为规范迹。一个态在子代数上是迹并不要求它对整个代数的任意两个元素也满足迹交换律。

</div>

## 第二百章

<div data-mb-solution="ch200-ex01-answer" data-mb-for="ch200-ex01">

**200.1 解。** 首尾字母 $a,a^{-1}$ 互逆，剥去后剩 $b^2$，为循环约化字，故取 $u=a,v=b^2$。两个方向 $v^+=bbb\cdots$、$v^-=b^{-1}b^{-1}b^{-1}\cdots$；左乘 $a$ 无消去，因此 $g^+=abbb\cdots$、$g^-=ab^{-1}b^{-1}b^{-1}\cdots$。

</div>

<div data-mb-solution="ch200-ex02-answer" data-mb-for="ch200-ex02">

**200.2 解。** 证明中可取 $L=5,K=4$，而 $|v|=2$。只要 $2n\ge L+K=9$，则外部方向至多消去三对字母，输出保留至少五个吸引方向的首字母。因此取 $n\ge5$ 是可行的统一保证。这不是主张最小迭代次数必为五。

</div>

<div data-mb-solution="ch200-ex03-answer" data-mb-for="ch200-ex03">

**200.3 解。** $v^{-1}=b^{-1}a^{-1}$，其首字母与 $\omega$ 的首字母 $b$ 不同，因此左乘 $v^n$ 不发生消去，得到 $(ab)^n bbb\cdots$。它含有 $v^+=(ab)(ab)\cdots$ 的长度 $2n$ 前缀，所以在前缀拓扑下趋于 $v^+$。

</div>

<div data-mb-solution="ch200-ex04-answer" data-mb-for="ch200-ex04">

**200.4 解。** 目标有限字为 $w=ab^{-1}$，禁止桥接字母 $b$（是末尾的逆）和 $a$（是 $\omega$ 首字母的逆）。任选 $s=b^{-1}$，取 $g=ab^{-1}b^{-1}$。拼接 $g\omega$ 不发生消去，结果 $ab^{-1}b^{-1}a^{-1}a^{-1}\cdots$ 以 $ab^{-1}$ 起始，故命中目标柱。

</div>

<div data-mb-solution="ch200-ex05-answer" data-mb-for="ch200-ex05">

**200.5 解。** $\operatorname{Fix}(a)=\{a^\infty,(a^{-1})^\infty\}$，$\operatorname{Fix}(b)=\{b^\infty,(b^{-1})^\infty\}$。四点有限集合闭且无内点，因为边界无孤立点；其补集即公共非固定点，故稠密开。虽然这符合有限测试的拓扑自由性，各生成元仍有非空固定点，因而作用不自由。

</div>

## 第二百零一章

<div data-mb-solution="ch201-ex01-answer" data-mb-for="ch201-ex01">

**201.1 解。** 由 Fourier 系数定义，四项分别为 $f_e,f_a,f_b,0$。位置 $(a,e)$ 的群指标为 $a e^{-1}=a$，故块为 $\pi_0(\gamma_{a^{-1}}(f_a))$；位置 $(e,b^{-1})$ 的群指标为 $e(b^{-1})^{-1}=b$，故块为 $\pi_0(\gamma_e(f_b))=\pi_0(f_b)$。

</div>

<div data-mb-solution="ch201-ex02-answer" data-mb-for="ch201-ex02">

**201.2 解。** 平凡作用使每个 $\gamma_g=\operatorname{id}_A$，由协变关系 $u_g a u_g^*=a$，即与 $A$ 全部元素交换。若 $g\ne e$，$E(u_g)=0$；若它位于 $A$，则应被 $E$ 固定，故会有 $u_g=0$，与酉性矛盾。所以 $u_g\notin A$，此情形对角不极大交换。

</div>

<div data-mb-solution="ch201-ex03-answer" data-mb-for="ch201-ex03">

**201.3 解。** $a$ 将柱 $[b]$ 无消去地送进柱 $[ab]$，故 $\gamma_a(p_b)=p_{ab}$。两柱 $[b],[ab]$ 不交，于是 $p_b u_a p_b=p_b\gamma_a(p_b)u_a=0$。反之 $b[b]=[bb]\subseteq[b]$，所以 $p_bu_b p_b=p_b p_{bb} u_b=p_{bb}u_b$，为非零投影与酉元的乘积，故非零。

</div>

<div data-mb-solution="ch201-ex04-answer" data-mb-for="ch201-ex04">

**201.4 解。** 证明中的误差界变为 $\|a x a-a E(x)a\|<2\delta$。若 $J\cap A=0$，由商映射在 $A$ 上等距就有 $\|aE(x)a\|<2\delta$，但该范数又大于 $3c/4$。因此任取 $2\delta\le3c/4$ 即矛盾，特别取严格条件 $\delta<3c/8$ 即可；证明中的 $c/8$ 是更保守的有效选择。

</div>

<div data-mb-solution="ch201-ex05-answer" data-mb-for="ch201-ex05">

**201.5 解。** 令 $O=\{x:f(x)>0\}$，非空开。极小性给每个点的轨道命中 $O$，所以 $\{gO:g\in G\}$ 覆盖 $X$。紧性第一次用于取有限子覆盖，记为 $g_1O,\ldots,g_mO$。于是 $h=\sum_k\gamma_{g_k}(f)$ 连续非负，且每点至少有一项严格正，故 $h(x)>0$。紧性第二次用于使连续函数 $h$ 取得严格正的最小值，所以 $1/h$ 有界连续，$h$ 在 $C(X)$ 中可逆。

</div>

## 第二百零二章

<div data-mb-solution="ch202-ex01-answer" data-mb-for="ch202-ex01">

**202.1 解。** $d=4,q=3$，故四层分别为 $\mathbb C^4,\bigoplus_1^4 M_3,\bigoplus_1^4 M_9,\bigoplus_1^4 M_{27}$。第二层共有四块 $9\times9$ 矩阵，其复向量空间维数为 $4\cdot9^2=324$。

</div>

<div data-mb-solution="ch202-ex02-answer" data-mb-for="ch202-ex02">

**202.2 解。** $Jz=(3,3,3,3)^{\mathsf T}$、$Pz=(0,1,0,2)^{\mathsf T}$，故 $Cz=Jz-Pz=(3,2,3,1)^{\mathsf T}$。其坐标和为九，即原秩和三的 $q=3$ 倍，符合每个旧秩一投影被复制到三个新块。

</div>

<div data-mb-solution="ch202-ex03-answer" data-mb-for="ch202-ex03">

**202.3 解。** 由 (202.4)，$C^{-1}e_a=-e_{a^{-1}}+\mathbf1/3$，$C^{-1}\mathbf1=-\mathbf1+4\mathbf1/3=\mathbf1/3$。又 $Ce_{a^{-1}}=\mathbf1-e_a$、$C\mathbf1=3\mathbf1$，故第一式乘 $C$ 得 $-(\mathbf1-e_a)+\mathbf1=e_a$，第二式乘 $C$ 得 $\mathbf1$，核对无误。

</div>

<div data-mb-solution="ch202-ex04-answer" data-mb-for="ch202-ex04">

**202.4 解。** $d=6,q=5$，第两层每个块为 $M_{25}$，故单位秩向量是 $25\mathbf1\in\mathbb Z^6$。由 $C^{-2}(25\mathbf1)=\mathbf1$，其在 $\mathbb Z^5\oplus\mathbb Z[1/5]$ 分解中的标记为 $(0,1)$。

</div>

<div data-mb-solution="ch202-ex05-answer" data-mb-for="ch202-ex05">

**202.5 解。** $e_4=\mathbf1-e_1-e_2-e_3$，所以
$$
y=2e_1-e_2+3e_4+\tfrac19\mathbf1
=-e_1-4e_2-3e_3+\tfrac{28}{9}\mathbf1 .
$$
直和坐标为 $((-1,-4,-3),28/9)$。它的有理分母部分是 $3$ 的幂作分母，确在要求的子群内。

</div>

## 第二百零三章

<div data-mb-solution="ch203-ex01-answer" data-mb-for="ch203-ex01">

**203.1 解。** 三者坐标和分别为 $1,0,-1$，除以 $d=4$ 得迹值 $1/4,0,-1/4$。由 (203.3)，只有 $y$ 属于正锥；$z$ 是非零零和元素，不属于正锥（其负亦不为正）；$w$ 坐标和负，不属于正锥。

</div>

<div data-mb-solution="ch203-ex02-answer" data-mb-for="ch203-ex02">

**203.2 解。** $Jy=\mathbf1$、$Py=(-1,2,0,0)^{\mathsf T}$，故 $Cy=(2,-1,1,1)^{\mathsf T}$，尚有负坐标。再乘 $C$，坐标和为三，$P(Cy)=(-1,2,1,1)^{\mathsf T}$，得 $C^2y=(4,1,2,2)^{\mathsf T}$，全部非负。故 $y$ 可在阶段二由该秩向量表示，且各秩均不超过阶段二的块阶数九。

</div>

<div data-mb-solution="ch203-ex03-answer" data-mb-for="ch203-ex03">

**203.3 解。** $F_3$ 有 $d=6,q=5$。第两层各秩一迹值为 $1/(6\cdot5^2)=1/150$，所以单块秩三的投影迹为 $3/150=1/50$。亦可写为 $(1/6)(3/25)$，而 $3/25\in\mathbb Z[1/5]$，确在 $(1/6)\mathbb Z[1/5]$ 中。

</div>

<div data-mb-solution="ch203-ex04-answer" data-mb-for="ch203-ex04">

**203.4 解。** 两者迹均为 $1/4$，迹差零；K 类差为 $e_a-e_b$，是非零零和整数向量。因此不等价。若一个次等价于另一个，则部分等距元的值域投影不超过另一投影且两者迹相同，故差投影迹为零。此 AF 核上的归一迹忠实：它是第 199 章忠实 KMS 态的限制。故差投影必须为零，次等价升级为等价，矛盾。因此两者均不能次等价于对方，更不能严格次等价。

</div>

<div data-mb-solution="ch203-ex05-answer" data-mb-for="ch203-ex05">

**203.5 解。** $F_3$ 的图代数 $K_0=\mathbb Z^3\oplus\mathbb Z/2$，整数向量 $\mathbf1$ 在余核中为单位类 $(0,\overline1)$。由 (203.5)，不论 $\mathbf1$ 来自阶段零还是 $C^{-1}\mathbf1$ 来自阶段一，所对应的秩向量均是 $\mathbf1$，因此两者在整个图代数中的像相同，均为 $(0,\overline1)$。然而在 AF 核中两者是不同有理坐标，迹值分别为一和 $1/5$，体现包含映射可识别原来不同的 K 类。

</div>

## 第二百零四章

<div data-mb-solution="ch204-ex01-answer" data-mb-for="ch204-ex01">

**204.1 解。** $d=4,q=3$。图路径初始投影为终点 $p_s$，迹态值（KMS 态值）为 $1/4$，故 $\|S_\lambda\Omega\|^2=\phi(S_\lambda^*S_\lambda)=1/4$。而值域投影权为 $1/(d q^2)=1/36$，故 $\|S_\lambda^*\Omega\|^2=1/36=3^{-2}/4$，恰为 (204.2) 在度数二时的值。

</div>

<div data-mb-solution="ch204-ex02-answer" data-mb-for="ch204-ex02">

**204.2 解。** $F_3$ 的 $q=5$，所以 $J(x\Omega)=5^{3/2} x^*\Omega$。由 (204.2) $\|x^*\Omega\|^2=5^{-3}\|x\Omega\|^2$，故 $J$ 不改变向量范数。再应用 $J$ 时内向量 $x^*\Omega$ 度数为 $-3$，乘因子 $5^{-3/2}$ 并取伴随，与前因子相消且双重伴随恢复 $x$，得到 $x\Omega$。

</div>

<div data-mb-solution="ch204-ex03-answer" data-mb-for="ch204-ex03">

**204.3 解。** 由定理 204.4 的计算，$R(a)(x\Omega)=q^{-(-2)/2}x a\Omega=qxa\Omega$。其 Hilbert 度数为 $1-2=-1$，所以在 $H_{-1}$；再左乘度数四的 $b$，得到 $q b x a\Omega\in H_3$（若乘积为零，仍属于该子空间）。

</div>

<div data-mb-solution="ch204-ex04-answer" data-mb-for="ch204-ex04">

**204.4 解。** 各 $\eta_n$ 两两正交，因此 $\|\xi\|^2=\sum_{n\ge1}3^{-2n}<\infty$，确为 Hilbert 向量。$\Delta$ 在 $H_{-n}$ 上的特征值为 $3^n$，故定义域检验的和为 $\sum_{n\ge1}(3^n)^2 3^{-2n}=\sum_{n\ge1}1=\infty$，不在 $\operatorname{Dom}(\Delta)$。平方根的检验和为 $\sum_{n\ge1}3^n 3^{-2n}=\sum_{n\ge1}3^{-n}<\infty$，故在 $\operatorname{Dom}(\Delta^{1/2})$。

</div>

<div data-mb-solution="ch204-ex05-answer" data-mb-for="ch204-ex05">

**204.5 解。** 当 $r=4$，$q=7$，模谱为 $\{7^k:k\in\mathbb Z\}\cup\{0\}$，最小正周期为 $2\pi/\log7$。在每个 $H_n$ 取单位向量 $\xi_n$（$n\to+\infty$），则 $\|\Delta\xi_n\|=7^{-n}\to0$。若存在有界逆，则 $1=\|\xi_n\|\le\|\Delta^{-1}\|\|\Delta\xi_n\|\to0$，矛盾。零不是特征值只说明核为零，不给出谱距零的正下界。

</div>

## 第二百零五章

<div data-mb-solution="ch205-ex01-answer" data-mb-for="ch205-ex01">

**205.1 解。** 对 $F_2$，$d=4,q=3$，边 $S_e$ 的初始投影为终点投影，态值 $1/4$；值域投影为长度一图路径投影，态值 $1/(d q)=1/12$。两者不同，故取中心化条件中的测试元 $y=S_e^*$ 即发现失败，所以 $S_e\notin M_{\widetilde\phi}$。

</div>

<div data-mb-solution="ch205-ex02-answer" data-mb-for="ch205-ex02">

**205.2 解。** 周期作用为星自同态，所以 $\overline\alpha_t(xy)=e^{ikt}e^{-ikt}xy=xy$，同样 $\overline\alpha_t(yx)=yx$，二者属于固定代数 $N$。若 $k\ne0$，非零 $x,y$ 各自并非固定：可取 $t$ 使相位 $e^{ikt}\ne1$。因此两个乘积固定不推出两个因子固定；如果某因子本来为零，它当然固定，也不改变上述一般判据。

</div>

<div data-mb-solution="ch205-ex03-answer" data-mb-for="ch205-ex03">

**205.3 解。** $F_3$ 给 $d=6,q=5$。第 3 层为六块 $M_{5^3}=M_{125}$，任一秩一投影迹为 $1/(d q^3)=1/(6\cdot125)=1/750$。六块全体秩一单位的权和为 $6\cdot125/750=1$，符合迹归一化。

</div>

<div data-mb-solution="ch205-ex04-answer" data-mb-for="ch205-ex04">

**205.4 解。** 定义 $\tau_z(x)=\tau(zx)/\tau(z)$。中央性及忠实正规归一迹保证它是归一化正规迹。它在 AF 核 $\mathcal F$ 上的限制为归一化迹；定理 203.3 的唯一性在这里使用，给 $\tau_z|_{\mathcal F}=\tau|_{\mathcal F}$。再因两者正规且 $\mathcal F$ 在 $N$ 超弱稠密，故两者在 $N$ 全体一致。但 $\tau_z(z)=\tau(z^2)/\tau(z)=1$，而非平凡投影由迹忠实得 $0<\tau(z)<1$，矛盾。

</div>

<div data-mb-solution="ch205-ex05-answer" data-mb-for="ch205-ex05">

**205.5 解。** $h$ 的虚幂相互交换，故 $\sigma_s(h^{it})=h^{is}h^{it}h^{-is}=h^{it}$ 对所有 $s$，即 $h^{it}\in N$。若 $x\in N$，有 $\sigma_t(x)=x=h^{it}x h^{-it}$，故 $h^{it}x=xh^{it}$，所以 $h^{it}\in N'$。由 $N$ 因子，$N\cap N'=\mathbb C1$（在 $N'$ 取作用空间中的交换子），故 $h^{it}$ 只能为标量；标量不能产生非平凡共轭，因此模群恒等。这与已得的非零整数规范度数的模动态矛盾。

</div>

## 第二百零六章

<div data-mb-solution="ch206-ex01-answer" data-mb-for="ch206-ex01">

**206.1 解。** $v=S_{a,a}+S_{a^{-1},a^{-1}}+S_{b,b}+S_{b^{-1},b^{-1}}$，$p=p_{aa}+p_{a^{-1}a^{-1}}+p_{bb}+p_{b^{-1}b^{-1}}$。每个长度二柱权为 $1/(4\cdot3)=1/12$，所以 $\tau_\mathcal F(p)=4/12=1/3$，而 $\tau_\mathcal F(1-p)=2/3$，与 $v$ 的值域真小于单位一致。

</div>

<div data-mb-solution="ch206-ex02-answer" data-mb-for="ch206-ex02">

**206.2 解。** $F_3$ 中 $q=5$，由 $\tau_\mathcal F(p_n)=q^{-n}$，三项迹为 $1/5,1/25,1/125$。因 $p_3\le p_1$，其差为投影，迹为 $1/5-1/125=24/125$。

</div>

<div data-mb-solution="ch206-ex03-answer" data-mb-for="ch206-ex03">

**206.3 解。** 取 $a=xv^{*3}$，度数为零，属于 $\mathcal F$；有 $a v^3=x$，且 $a p_3=xv^{*3}v^3v^{*3}=a$。若另有 $b p_3=b$ 且 $b v^3=x$，右乘 $v^{*3}$ 得 $b=b p_3=xv^{*3}=a$，故在这条支撑限制下唯一。

</div>

<div data-mb-solution="ch206-ex04-answer" data-mb-for="ch206-ex04">

**206.4 解。** 在 $\lambda$ 起点 $a$ 添加自环 $(a,a)$，新路径为 $(a,a)(a,b)$；在 $\kappa$ 起点 $b$ 添加自环 $(b,b)$，新路径为 $(b,b)(b,b)$。由 (206.4)，$\theta(S_\lambda S_\kappa^*)$ 为这两新路径部分等距元的第一个乘第二个伴随。两新路径终点均为 $b$，长度均为二，所以矩阵单位在规范度数零、$\mathcal F_2$ 的终点 $b$ 块内。

</div>

<div data-mb-solution="ch206-ex05-answer" data-mb-for="ch206-ex05">

**206.5 解。** $F_2$ 中 $C^{-1}e_a=-e_{a^{-1}}+\mathbf1/3$，故其坐标和为 $-1+4/3=1/3$，迹为 $(1/3)/4=1/12$，等于原 $e_a$ 迹 $1/4$ 的三分之一。又 $C^{-1}\mathbf1=\mathbf1/3$，其迹为 $1/3$，恰是原单位迹一的三分之一。

</div>

## 第二百零七章

<div data-mb-solution="ch207-ex01-answer" data-mb-for="ch207-ex01">

**207.1 解。** $q=3$，根据迹定义，三个阶段单位迹分别为 $1,3,9$。因 $e_0\le e_2$，差投影的迹为 $9-1=8$。又 $\beta(e_2)=e_1$，其迹为三，等于 $e_2$ 迹九乘 $1/3$，核对了尺度关系。

</div>

<div data-mb-solution="ch207-ex02-answer" data-mb-for="ch207-ex02">

**207.2 解。** 由 (207.2)，$\beta\beta^{-1}(\iota_n(a))=\beta(\iota_{n+1}(a))=\iota_{n+1}(\theta(a))=\iota_n(a)$；反向 $\beta^{-1}\beta(\iota_n(a))=\beta^{-1}(\iota_n(\theta(a)))=\iota_{n+1}(\theta(a))=\iota_n(a)$。原角同态缺少含幺逆，而在扩张中可进入较后阶段恢复原像，通过归纳极限关系得到真正的双向移位。

</div>

<div data-mb-solution="ch207-ex03-answer" data-mb-for="ch207-ex03">

**207.3 解。** $w$ 在角中为初始投影 $e$ 的等距元，故 $w^{*n}w^n=e$；又 $w^n=U^n e$，所以 $w^n w^{*n}=\beta^n(e)=\iota_0(v^n v^{*n})=\iota_0(p_n)$。在 $eDe=\iota_0(\mathcal F)$ 的归一迹 $t_0$ 下，该投影迹为 $q^{-n}$，与原 AF 核的序列一致。

</div>

<div data-mb-solution="ch207-ex04-answer" data-mb-for="ch207-ex04">

**207.4 解。** 四自环之和对应原 $v=\sum_s S_{s,s}$，故
$$
\sum_s T_{s,s}=\iota_0(vv^*)w=\iota_0(p)w=w.
$$
而由定理 207.6 的关系计算，$T_{s,s}^*T_{t,t}=\iota_0(S_{s,s}^*S_{t,t})$。若 $s\ne t$，不同边的部分等距元给零；若 $s=t$，初始投影为 $p_s$，故值为 $\iota_0(p_s)$。

</div>

<div data-mb-solution="ch207-ex05-answer" data-mb-for="ch207-ex05">

**207.5 解。** 群酉元 $U$ 为 $L$ 的乘子，闭双边理想在乘子左右乘下保持，所以 $U^{-n}e_0 U^n=e_n\in J$。每个 $\iota_n(a)=e_n\iota_n(a)e_n$ 属于 $J$，故所有阶段像在 $J$ 中；取范数闭包得 $D\subseteq J$。于是任意 $aU^k$（$a\in D$）由乘子保持仍属 $J$。有限和范数稠密于 $L$，故 $J$ 包含 $L$ 全部，得满角投影条件。

</div>

## 第二百零八章

<div data-mb-solution="ch208-ex01-answer" data-mb-for="ch208-ex01">

**208.1 解。** $(fu_g)(h u_{g^{-1}})=f\gamma_g(h)$ 属系数代数，所以迹为 $\int f(x)h(g^{-1}x)\,d\mu(x)$。由 $x=gy$ 的保测换元，这等于 $\int f(gy)h(y)\,d\mu(y)=\int h\,\gamma_{g^{-1}}(f)\,d\mu$。而交换后乘积正是 $h\gamma_{g^{-1}}(f)$，故迹值相等。

</div>

<div data-mb-solution="ch208-ex02-answer" data-mb-for="ch208-ex02">

**208.2 解。** $\widehat x(0)=f_0$、$\widehat x(1)=0$、$\widehat x(2)=f_2$。在加法群中 (208.1) 使用群指标 $i-j$，所以 $(3,1)$ 块为 $\pi_0(\gamma_{-3}(f_2))$。$(0,1)$ 的指标为 $-1$，该系数零，故块为零。

</div>

<div data-mb-solution="ch208-ex03-answer" data-mb-for="ch208-ex03">

**208.3 解。** 平凡作用即 $\gamma_g(a)=a$ 对所有 $a\in A$，协变关系于是给 $u_g a=a u_g$。然而非单位 $g$ 的单位 Fourier 系数为零，即 $E_A(u_g)=0$；若 $u_g\in A$ 应由期望固定，推出 $u_g=0$，与它是酉元矛盾。所以不在 $A$，这也反映作用非本质自由时对角不极大交换。

</div>

<div data-mb-solution="ch208-ex04-answer" data-mb-for="ch208-ex04">

**208.4 解。** $p=\mathbf1_Y\in A$ 为投影，群不变性给 $\gamma_g(p)=p$，因此它与所有 $u_g$ 交换，也与 $A$ 交换。两类生成元弱闭生成 $M$，故 $p\in Z(M)$。因 $0<\mu(Y)<1$，它既不是零也不是单位，所以中心非标量，$M$ 不为因子。定理 208.4 进一步表明本质自由时全部中心就是这种不变函数代数。

</div>

<div data-mb-solution="ch208-ex05-answer" data-mb-for="ch208-ex05">

**208.5 解。** 左乘若固定任一点 $h$，即 $gh=h$ 则 $g=e$，故自由；作用传递，均匀测度下不变集只能为空或全体，故遍历。记 $p_s=\mathbf1_{\{s\}}$，令
$$
E_{s,t}=p_s u_{s t^{-1}}p_t .
$$
因 $u_{s t^{-1}}p_tu_{s t^{-1}}^*=p_s$，这为部分等距元，$E_{s,t}^*=E_{t,s}$。正交单点投影与协变式给 $E_{s,t}E_{v,w}=0$ 若 $t\ne v$，而 $t=v$ 时恰为 $E_{s,w}$。这些非零矩阵单位的和 $\sum_s E_{s,s}=1$，且 $p_s=E_{s,s}$、$u_g=\sum_t E_{gt,t}$，所以生成整个交叉积，得 $M_{|G|}(\mathbb C)$。这是有限原子空间，未满足定理 208.4 的无原子假设，因此不矛盾。

</div>

## 第二百零九章

<div data-mb-solution="ch209-ex01-answer" data-mb-for="ch209-ex01">

**209.1 解。** 三个坐标不同且独立，概率 $p(1-p)p=p^2(1-p)$。移位 $g=3$ 的原像事件要求 $(3x)_0=x_{-3}=1$、$(3x)_2=x_{-1}=0$、$(3x)_5=x_2=1$，仍是三个不同坐标且分布相同，故概率不变。

</div>

<div data-mb-solution="ch209-ex02-answer" data-mb-for="ch209-ex02">

**209.2 解。** 每对坐标指标相等的概率为 $(1/2)^2+(1/2)^2=1/2$。十个不交坐标对的事件独立，故全部相等的概率为 $2^{-10}=1/1024$。固定点事件必须满足这些相等条件，故概率至多 $1/1024$；可选择任意更多不交对，极限给零。

</div>

<div data-mb-solution="ch209-ex03-answer" data-mb-for="ch209-ex03">

**209.3 解。** 加法群中例外集合是 $F-E=\{s-t:s\in F,t\in E\}$。计算得 $\{0,-2,1,-1,4,2\}=\{-2,-1,0,1,2,4\}$。当 $g$ 不在其中，$F\cap(g+E)=\varnothing$，两个函数各自依赖的坐标独立，故 $\langle f,\gamma_g(h)\rangle=\overline{\int f}\int h$ 精确成立，而不仅近似成立。

</div>

<div data-mb-solution="ch209-ex04-answer" data-mb-for="ch209-ex04">

**209.4 解。** 设 $\chi=\mathbf1_{\{x_e=1\}}$，则 $\tau(f)=p-p=0$，$\tau(f^2)=\mathbb E[(\chi-p)^2]=p-p^2=p(1-p)$。对 $g\ne e$，协变关系给 $u_gfu_g^*=\mathbf1_{\{x_g=1\}}-p$，它与原 $f$ 依赖两个不同坐标，因而独立，且均值都为零。故 $\tau(fu_gfu_g^*)=0$。

</div>

<div data-mb-solution="ch209-ex05-answer" data-mb-for="ch209-ex05">

**209.5 解。** $F_2$ 可数无限，二值均匀概率底空间非平凡，由定理 209.7，
$$
L^\infty(\{0,1\}^{F_2},(\tfrac12,\tfrac12)^{\otimes F_2})\rtimes F_2
$$
为 II$_1$ 因子，正规归一迹在有限 Fourier 和上取单位群系数的乘积概率积分，函数代数 $L^\infty(\{0,1\}^{F_2})$（使用该测度）是其 Cartan 对角。这里使用的是另一个概率保测作用（坐标置换保持乘积概率），而非自由群边界动作；普通群可和性也不是定理 208.4 或 209.7 的前提。因此自由群本身不可和、边界没有不变概率，与这个 Bernoulli 构造完全不冲突。

</div>

## 第二百一十章

<div data-mb-solution="ch210-ex01-answer" data-mb-for="ch210-ex01">

**210.1 解。** $A_1,A_3,A_6$ 分别要求 $(x_0,x_1)=(1,0)$、$(x_0,\ldots,x_3)=(1,0,0,0)$、$(x_0,\ldots,x_6)=(1,0,0,0,0,0,0)$。均匀独立坐标给概率 $1/4,1/16,1/128$。因 $A_6\subset A_3$，差集质量 $1/16-1/128=7/128$。

</div>

<div data-mb-solution="ch210-ex02-answer" data-mb-for="ch210-ex02">

**210.2 解。** 三次分别检查坐标 $\{0,1,2\}$、$\{-3,-2,-1\}$、$\{-6,-5,-4\}$。这些集合互不交，所以事件独立。各标记出现概率 $2^{-3}=1/8$，故三次均不发生的概率为 $(7/8)^3=343/512$。

</div>

<div data-mb-solution="ch210-ex03-answer" data-mb-for="ch210-ex03">

**210.3 解。** 时间零位于半开段 $[-2,3)$，包含 $-2,-1,0,1,2$ 五个点。时间三恰为右边下一段起点，属 $[3,9)$，包含 $3,4,5,6,7,8$ 六个点。边 $(2,3)$ 跨越标记，故不在同一关系类；$(3,4)$ 保留在后一段中，故在 $R_l$ 内。

</div>

<div data-mb-solution="ch210-ex04-answer" data-mb-for="ch210-ex04">

**210.4 解。** 当前完整段大小 $2+3+2=7$。若 $N_l=5$，它是过长段，保留原有 $2,3,2$ 三个连续细段；若 $N_l=8$，大小七不超过阈值，将三段合并成一个大小七的新段。两种情况下每一旧段完整地包含在某个新段，故均不拆开旧类。

</div>

<div data-mb-solution="ch210-ex05-answer" data-mb-for="ch210-ex05">

**210.5 解。** 取 $l=4$，遗漏上界为 $2^{-5}+2^{-4}=3/32$。塔质量公式给 $\mu(B_{l,1})+2\mu(B_{l,2})=1$，所以长度一的塔底质量为 $1-2/3=1/3$。

</div>

## 第二百一十一章

<div data-mb-solution="ch211-ex01-answer" data-mb-for="ch211-ex01">

**211.1 解。** 省略层级与塔长标号，按 (211.2)，$E_{20}E_{01}=E_{21}$（系数都为底点单位指标）。伴随 $E_{20}^*=E_{02}$，再乘 $E_{02}E_{20}=E_{00}$，即第零层投影 $1_B$。这些正是三阶矩阵单位的标准关系。

</div>

<div data-mb-solution="ch211-ex02-answer" data-mb-for="ch211-ex02">

**211.2 解。** 保测性使每层 $T^iB$ 测度都为 $1/10$，故各层投影迹值为 $1/10$；四层不交，整塔单位迹为 $4/10=2/5$。若底划分两个正测度部分 $D_1,D_2$，则两组 $E_{ij}(1_{D_1})$、$E_{ij}(1_{D_2})$ 各构成四阶矩阵单位，且不同底部分的矩阵乘积为零，所以生成两个正交的 $M_4$ 块。

</div>

<div data-mb-solution="ch211-ex03-answer" data-mb-for="ch211-ex03">

**211.3 解。** 采用层号从零开始的矩阵顺序：长度一塔上局部移位为零；长度二塔上为
$$
\begin{pmatrix}0&0\\1&0\end{pmatrix};
$$
长度三塔上为
$$
\begin{pmatrix}0&0&0\\1&0&0\\0&1&0\end{pmatrix}.
$$
每塔的最后一层均被送零，且每个非空塔都有最后一层，因此 $u_l$ 在这些块不是酉元。它只是初始投影为非最后层并集、值域投影为非第一层并集的部分等距元。

</div>

<div data-mb-solution="ch211-ex04-answer" data-mb-for="ch211-ex04">

**211.4 解。** 当 $l=6$，遗漏测度上界为 $2^{-7}+2^{-6}=3/128$，所以 $\|u-u_l\|_2\le\sqrt{3/128}$。但 $u-u_l=u(1-1_{C_l})$ 为酉元与投影的乘积，若补集非零，其算子范数仍为一（若补集为零，范数为零）。因此平方范数趋零并不意味着算子范数也由这个界控制。

</div>

<div data-mb-solution="ch211-ex05-answer" data-mb-for="ch211-ex05">

**211.5 解。** 全部有限坐标柱指标生成函数 $\sigma$ 代数，作为乘法算子它们的 von Neumann 闭生成即整个 $A$。局部移位 $u_l$ 否则只在截断段内移动，但有界且强趋向群酉元 $u$，所以弱闭生成代数还含有 $u$ 和它的所有整数幂。按群测度空间定义，$A$ 与 $u$ 共同弱闭生成 $M$，故这些有限维代数的并强稠密。若只得到对角柱指标，闭生成只有交换的 $A$，而 $u$ 不在其中（其非单位 Fourier 指标导致 $E_A(u)=0$），故不足以恢复非交换的 $M$。

</div>

## 第二百一十二章

<div data-mb-solution="ch212-ex01-answer" data-mb-for="ch212-ex01">

**212.1 解。** 在坐标 $0,1,2,3$ 上平移概率依次为 $0,1/2,1/3,1/6$，原概率为 $1/2,1/3,1/6,0$。绝对差依次为 $1/2,1/6,1/6,1/6$，相加为 $1$；其余坐标均无贡献。

</div>

<div data-mb-solution="ch212-ex02-answer" data-mb-for="ch212-ex02">

**212.2 解。** 当 $0\le t<1/6$ 时，$F_t=\{0,1,2\}$；当 $1/6\le t<1/3$ 时，$F_t=\{0,1\}$；当 $1/3\le t<1/2$ 时，$F_t=\{0\}$；其后为空。前三段长度均为 $1/6$，所以首积分为 $(3+2+1)/6=1$。每个非空窗口都是整数连续段，沿 $1$ 平移后的对称差恰包含两个端点，故次积分为 $2(1/6+1/6+1/6)=1$，与练习 212.1 的平移差一致。

</div>

<div data-mb-solution="ch212-ex03-answer" data-mb-for="ch212-ex03">

**212.3 解。** $2+F=\{0,2,3,5\}$，交集为 $\{0,3\}$，对称差为 $\{-2,1,2,5\}$，大小为四。左式 $1-2/4=1/2$，右式 $4/(2\cdot4)=1/2$。

</div>

<div data-mb-solution="ch212-ex04-answer" data-mb-for="ch212-ex04">

**212.4 解。** 对 $n\ge4$，每个 $k\in K$ 的边界大小均为 $2|k|$，总和为 $2(3+1+4)=16$，故总比值 $16/n$。要求 $16/n<1/10$ 等价于 $n>160$，最小整数为 $161$。

</div>

<div data-mb-solution="ch212-ex05-answer" data-mb-for="ch212-ex05">

**212.5 解。** 对每个 $g$，映射 $t\mapsto gt$ 为有限群的置换，故 $\sum_{t\in G}f_g(gt)=\sum_{t\in G}f_g(t)$。对 (212.2) 按全部 $t$ 求和，左边为零而右边至少为 $c|G|>0$，矛盾。这一求和再除以 $|G|$ 正给有限群的均匀不变均值。

</div>

## 第二百一十三章

<div data-mb-solution="ch213-ex01-answer" data-mb-for="ch213-ex01">

**213.1 解。** 对四点窗口，$\phi_F(k)=\max(4-|k|,0)/4$。四个值分别为 $1,3/4,1/2,0$，所以 $\beta_F\alpha_F(a u_{-2})=\tfrac12 a u_{-2}$。

</div>

<div data-mb-solution="ch213-ex02-answer" data-mb-for="ch213-ex02">

**213.2 解。** 对窗口回程减去原式，三个 Fourier 系数依次为 $2(3/4-1)=-1/2$、$3(1/2-1)=-3/2$ 与 $0-1=-1$。不同指标对应迹平方正交向量，每个 $u_k$ 迹平方范数一，所以平方误差为 $1/4+9/4+1=7/2$。

</div>

<div data-mb-solution="ch213-ex03-answer" data-mb-for="ch213-ex03">

**213.3 解。** 第一块总概率 $1/2$，归一平均 $(0/6+3/3)/(1/2)=2$；第二块平均为 $2$。因此期望后的三个值全是 $2$，原积分 $0+1+1=2$，期望保持积分。原到期望的平方误差为 $(0-2)^2/6+(3-2)^2/3+(2-2)^2/2=1$。

</div>

<div data-mb-solution="ch213-ex04-answer" data-mb-for="ch213-ex04">

**213.4 解。** 不需要 $v$ 或 $w$ 单独保持全矩阵的均匀迹，因为 $qj$ 为直和代数上的恒等映射，故复合 $wv$ 等于 $\beta_F\iota E_{\mathcal P}^{(n)}\alpha_F$，依次保持相应迹直至返回 $M$。完全正 Schwarz 给 $(wv(x))^*wv(x)\le wv(x^*x)$，施加原迹得到 $\|wv(x)\|_2^2\le\tau(x^*x)=\|x\|_2^2$。

</div>

<div data-mb-solution="ch213-ex05-answer" data-mb-for="ch213-ex05">

**213.5 解。** 单点函数代数为 $\mathbb C$，正规协变表示中的函数皆为标量；交叉积仅由群左正规酉元弱闭生成，所以正是 $L(F_2)$。自由群不可和，推论 177.4 或定理 213.4 给其非内射。平凡作用不是本质自由的，因为每个 $g\ne e$ 固定整个单点空间；本章的内射性判别并未要求本质自由，也未借助 Cartan 对角和遍历作用的 II$_1$ 因子构造。

</div>

## 第二百一十四章

<div data-mb-solution="ch214-ex01-answer" data-mb-for="ch214-ex01">

**214.1 解。** $\int a=3/3=1$，$\int b=2/4-1=-1/2$。按 (214.1)，期望为 $u_2-\tfrac12u_{-1}$。

</div>

<div data-mb-solution="ch214-ex02-answer" data-mb-for="ch214-ex02">

**214.2 解。** 协变关系给 $u_b(fu_a)u_b^*=\gamma_b(f)u_{bab^{-1}}$，所以唯一可能非零的系数在 $g=bab^{-1}$，值为 $\gamma_b(f)$。自由群中 $bab^{-1}$ 为长度三的既约字，$a$ 是长度一的既约字，故不同；于是 $g=a$ 的系数为零。

</div>

<div data-mb-solution="ch214-ex03-answer" data-mb-for="ch214-ex03">

**214.3 解。** 作用平凡意味着 $\gamma_h(p)=p$，所以每个 $u_h$ 与 $p$ 交换，即 $p\in B'\cap M$。但第一点的概率为 $1/2$，故 $\mathcal E(p)=\tfrac12 1$，与非平凡投影 $p$ 不同。如果 $p$ 属于 $B$，期望应固定它，因此 $p\notin B$。

</div>

<div data-mb-solution="ch214-ex04-answer" data-mb-for="ch214-ex04">

**214.4 解。** 群平移对三个点传递，故不变集合只有空集和全体，作用遍历；由定理 214.3，$B$ 为 MASA。其群酉元 $u_0,u_1,u_2$ 构成三维线性空间并由有限群关系闭合，故 $B=L(G)$ 是三维交换代数。令 $\zeta=e^{2\pi i/3}$，则 $p=\tfrac13(1+u_1+u_2)$ 是非零投影且 $u_1p=p$，所以 $pB=\mathbb Cp$，是原子。与无限群限定下的推论 214.5 不矛盾。

</div>

<div data-mb-solution="ch214-ex05-answer" data-mb-for="ch214-ex05">

**214.5 解。** 矩阵系数可能非零只能在 $(k+F)\cap E\ne\varnothing$ 时发生。例外集合 $E-F=\{1-0,1-2,5-0,5-2\}=\{-1,1,3,5\}$。其外矩阵系数必为零；在集合内是否真的非零还取决于相交坐标上的具体向量。

</div>

## 第二百一十五章

<div data-mb-solution="ch215-ex01-answer" data-mb-for="ch215-ex01">

**215.1 解。** 在加法群中，指标 $h+g+k=2+g-1=1+g$。应用 (215.3)，两个加权相关系数分别为 $(1/2)(1/4)=1/8$ 与 $(1/2)(-1/2)=-1/4$，故期望为 $\tfrac18 u_1-\tfrac14u_4$。两个群指标不同，迹平方范数平方为 $1/64+1/16=5/64$。

</div>

<div data-mb-solution="ch215-ex02-answer" data-mb-for="ch215-ex02">

**215.2 解。** 由 (215.2)，群 Fourier 系数的平方和不超过四。因此补集部分至多为 $(1/20)^2\cdot4=1/100$。有限集 $D$ 上各固定群系数趋零，故有限和趋零；整个平方范数平方的上极限至多为 $1/100$。若要求范数自身的上极限，则为至多 $1/10$。

</div>

<div data-mb-solution="ch215-ex03-answer" data-mb-for="ch215-ex03">

**215.3 解。** $a$ 为零均值且在二值底空间上取 $\pm1/2$，故 $g=0$ 时积分 $\int a^2=1/4$。若 $g\ne0$，$\gamma_g(a)$ 只依赖第 $g$ 坐标，与 $a$ 独立，且两者均值为零，故积分为零。由 (215.3) 取 $h=k=0$，期望为相关系数乘 $u_g$，所以其平方范数在 $g=0$ 时为 $1/4$，其他 $g$ 时为零。

</div>

<div data-mb-solution="ch215-ex04-answer" data-mb-for="ch215-ex04">

**215.4 解。** $\gamma_n(w)=e^{-2\pi i n\alpha}w$，因此 $w u_n w^*=e^{2\pi i n\alpha}u_n$。群酉元均被送到自身的非零标量倍数，所以 $wBw^*=B$。另一方面由 (214.1)，$\mathcal E(w)=\int_{\mathbb T}z\,d\mu(z)=0$；若 $w\in B$，应有 $\mathcal E(w)=w\ne0$，矛盾。

</div>

<div data-mb-solution="ch215-ex05-answer" data-mb-for="ch215-ex05">

**215.5 解。** 对任意自同构 $\theta$，酉元 $v$ 正规化 $A$ 当且仅当 $\theta(v)$ 正规化 $\theta(A)$；这是将 $vAv^*=A$ 应用 $\theta$ 后得到的等价条件。若 $\theta(A)=B$，由于 $A$ 的正规化酉元弱闭生成整个 $M$，而自同构保持 von Neumann 代数的生成（星同构保持投影上确界，故正规），$B$ 的正规化酉元也应生成整个 $M$。但推论 215.4 说其只生成 $B$，而 $M$ 为非交换因子，$B$ 交换，二者不等。这否定所有 von Neumann 代数自同构，当然包括由环境酉元实施的内自同构。

</div>

## 第二百一十六章

<div data-mb-solution="ch216-ex01-answer" data-mb-for="ch216-ex01">

**216.1 解。** 对称差为 $S\triangle R=\{e,ab\}$，非空，故 $w_Sw_R=w_{\{e,ab\}}$，其均值为零。$w_S,w_R$ 都为单位正交向量，故差的平方范数为 $1+1=2$。

</div>

<div data-mb-solution="ch216-ex02-answer" data-mb-for="ch216-ex02">

**216.2 解。** $aS=\{a,a^2\}$，$bS=\{b,ba\}$，两者均不含单位，故与 $S$ 不同。由 (216.1) 与 Walsh 正交性，两项平方范数各为二，总和为四。

</div>

<div data-mb-solution="ch216-ex03-answer" data-mb-for="ch216-ex03">

**216.3 解。** AM–GM 不等式给 $3t+1/t\ge2\sqrt{3t(1/t)}=2\sqrt3$，等号条件 $3t=1/t$ 即 $t=1/\sqrt3$。此时根点系数为 $4t=4/\sqrt3\le2\sqrt3$，符合引理的共同上界。

</div>

<div data-mb-solution="ch216-ex04-answer" data-mb-for="ch216-ex04">

**216.4 解。** $\mu(D)(1-\mu(D))=1/4$，由 (216.5) 得两边界和至少 $\kappa/4=1-\sqrt3/2>0$。若每个边界都严格小于 $\kappa/8$，和就严格小于 $\kappa/4$，矛盾。

</div>

<div data-mb-solution="ch216-ex05-answer" data-mb-for="ch216-ex05">

**216.5 解。** 由 (216.4) 两个生成元位移平方和至少为 $\kappa$。因此其中至少一个平方不小于 $\kappa/2$，取平方根得要求。若一列零均值单位向量对全部固定群元素的位移趋零，特别是对这两个生成元同时趋零，便违反此独立于向量的固定正下界。

</div>

## 第二百一十七章

<div data-mb-solution="ch217-ex01-answer" data-mb-for="ch217-ex01">

**217.1 解。** 单位 Fourier 系数为 $3\,1$，所以 $E_A(x)=3\,1$、$\tau(x)=3$。两个非单位 Fourier 系数为 $2w_{\{e\}}$ 和 $-w_{\{a\}}$，各 Walsh 函数平方范数为一，由 (217.1)，非对角质量为 $4+1=5$。由于对角恰等于迹乘单位，到标量的平方距离同为五。

</div>

<div data-mb-solution="ch217-ex02-answer" data-mb-for="ch217-ex02">

**217.2 解。** 由协变关系及 (216.1)，$u_b x u_b^*=w_{\{b,b^2\}}u_{bab^{-1}}$。原 $\xi_x$ 是支撑在 $a$ 的单位点质量向量，$U_b\xi_x$ 是支撑在 $bab^{-1}$ 的单位点质量向量，两点互异，所以标量位移范数为 $\sqrt2$。两算子的 Fourier 指标也是这两个不同群字，系数均为单位平方范数，故算子位移范数同为 $\sqrt2$，(217.2) 在此达到等号。

</div>

<div data-mb-solution="ch217-ex03-answer" data-mb-for="ch217-ex03">

**217.3 解。** 两交换子平方和至多 $2/10000=1/5000$，故由 (217.5) 到标量的平方距离至多 $258/5000=129/2500$。

</div>

<div data-mb-solution="ch217-ex04-answer" data-mb-for="ch217-ex04">

**217.4 解。** 由酉性 $\|v\|_2^2=1$，展开迹平方范数得到 $\|v-\tau(v)1\|_2^2=1-|\tau(v)|^2$。代入 (217.5) 有 $1-|\tau(v)|^2\le258/516=1/2$，即 $|\tau(v)|^2\ge1/2$，取非负平方根即得。

</div>

<div data-mb-solution="ch217-ex05-answer" data-mb-for="ch217-ex05">

**217.5 解。** 投影满足 $p^2=p=p^*$，所以 $\|p-\tfrac12 1\|_2^2=\tau(p)-\tau(p)^2=1/4$。由 (217.5)，$1/4\le258 D(p)$，于是 $D(p)\ge1/(4\cdot258)=1/1032$。任何由半迹投影组成的中心序列都必须使 $D(p_n)\to0$，与这个对所有投影统一成立的正下界矛盾。

</div>

## 第二百一十八章

<div data-mb-solution="ch218-ex01-answer" data-mb-for="ch218-ex01">

**218.1 解。** 位置用加法表示。$1+\{1,3\}=\{2,4\}$，故 $pq=(\{0,2\}\triangle\{2,4\},0)=(\{0,4\},0)$。$-1+\{0,2\}=\{-1,1\}$，故 $qp=(\{1,3\}\triangle\{-1,1\},0)=(\{-1,3\},0)$。逆元为 $p^{-1}=(-1+\{0,2\},-1)=(\{-1,1\},-1)$。

</div>

<div data-mb-solution="ch218-ex02-answer" data-mb-for="ch218-ex02">

**218.2 解。** 根据命题 218.2，$V_pV_q=V_{pq}=w_{\{0,4\}}u_0=w_{\{0,4\}}$（此处 $u_0=1$）。配置非空，Walsh 函数均值为零，故规范迹为零，特别地它不可能等于迹为一的单位元。

</div>

<div data-mb-solution="ch218-ex03-answer" data-mb-for="ch218-ex03">

**218.3 解。** 由 (218.3) 共轭所得元素为 $(\{n,n+2\},0)$。其配置最小整数为 $n$，所以不同 $n$ 给出的配置不同，证明此共轭类无限。

</div>

<div data-mb-solution="ch218-ex04-answer" data-mb-for="ch218-ex04">

**218.4 解。** 由 (218.6) 得配置 $\{0,1\}\triangle\{t,t+1\}$，位置仍为 $1$。当 $t=0$ 时配置为空；$t=1$ 时配置为 $\{0,2\}$；$t=2$ 时配置为 $\{0,1,2,3\}$。

</div>

<div data-mb-solution="ch218-ex05-answer" data-mb-for="ch218-ex05">

**218.5 解。** 三个群元素不同且均非单位，故各规范迹为零，$\tau(x)=0$；由命题 218.3 它们对应的酉元构成单位正交向量，所以 $\|x\|_2^2=|2|^2+|-1|^2+|3|^2=14$。

</div>

## 第二百一十九章

<div data-mb-solution="ch219-ex01-answer" data-mb-for="ch219-ex01">

**219.1 解。** 连接顶点集为 $\{e,b,a,ab\}$，最小子树由边 $(e,b),(e,a),(a,ab)$ 构成，共三边。配置差有 $a,ab$ 两灯，所以 (219.2) 给 $d(p,q)=2\cdot3+2=8$。

</div>

<div data-mb-solution="ch219-ex02-answer" data-mb-for="ch219-ex02">

**219.2 解。** $p_1$ 的连接子树为单点 $e$，配置差一灯，距离一。$p_2$ 的树为从 $e$ 到 $ab$ 的两边路径、配置差为空，距离四。$p_3$ 的树为同样的两边路径、配置差一灯，距离五。若无单灯检验，单位与非单位 $p_1$ 的分离计数会是零，不能定义距离。

</div>

<div data-mb-solution="ch219-ex03-answer" data-mb-for="ch219-ex03">

**219.3 解。** $rp=(\{e,b\}\triangle\{a^2\},a)=(\{e,b,a^2\},a)$，$rq=(\{e,b\}\triangle\{a^2b\},ab)=(\{e,b,a^2b\},ab)$。新配置差为 $\{a^2,a^2b\}=a\{a,ab\}$，位置也从 $e,b$ 左平移为 $a,ab$，所以连接树由原图整体左平移，边数仍三，总距离仍八。

</div>

<div data-mb-solution="ch219-ex04-answer" data-mb-for="ch219-ex04">

**219.4 解。** 若位置 $e$，且配置含任何非单位顶点，则子树至少一边、配置差至少一灯，总距离至少三，不在球内。因此这类位置仅配置为空或 $\{e\}$，分别距离零、一，共两个元素。若位置非单位，则树边至少一，灯非空时总距离至少三；故球内只能无灯且位置词长一，距离二。自由群 $F_2$ 有四个长度一的群元素，因此此球总元素数为 $2+4=6$。

</div>

<div data-mb-solution="ch219-ex05-answer" data-mb-for="ch219-ex05">

**219.5 解。** 距离球有限，故该正交投影有限秩。$K_t$ 在群酉元正交基上的特征值为 $e^{-t\ell(p)}$，在 $\ell(p)>L$ 的被截去部分其上确界至多 $e^{-tL}$，其余方向误差为零，故得到所需算子范数界。取 $L\ge t^{-1}\log(1/\varepsilon)$ 即可使该界不超过 $\varepsilon$。这里只把 $Q_L$ 用作平方空间截断，未将它当成代数上的完全正映射。

</div>

## 第二百二十章

<div data-mb-solution="ch220-ex01-answer" data-mb-for="ch220-ex01">

**220.1 解。** 取逆式 $b(g^{-1})=-\pi(g^{-1})b(g)$，由于 $\pi$ 为酉表示，范数不变，得第一结论。余循环式给 $b(gh)-b(g)=\pi(g)b(h)$，范数正为 $\|b(h)\|$。

</div>

<div data-mb-solution="ch220-ex02-answer" data-mb-for="ch220-ex02">

**220.2 解。** 因 $b(s^2)=b(1_W)=0$，余循环式给 $b(s)+\pi(s)b(s)=0$。故 $\pi(s)b(s)=-b(s)$。乘积法则右边两项分别是 $\pi(s)b(s)\otimes\delta_{1_W}$ 与 $b(s)\otimes\delta_{1_W}$，恰消去，等于 $\partial_0(1)=0$。

</div>

<div data-mb-solution="ch220-ex03-answer" data-mb-for="ch220-ex03">

**220.3 解。** $p$ 无灯且位置距单位一边，故长度为二；$q$ 的连接树有一边、配置一灯，长度为三。由 (220.10)，能量为 $0\cdot4+2\cdot1+3\cdot9=29$。由 (220.9)，生成算子像的平方范数为 $2^2\cdot1+3^2\cdot9=85$。

</div>

<div data-mb-solution="ch220-ex04-answer" data-mb-for="ch220-ex04">

**220.4 解。** $g_n$ 无灯且位置路径长 $n$，所以 $\ell(g_n)=2n$。系数平方和 $\sum_{n\ge1}n^{-3}$ 收敛，故 $\xi\in L^2$。导子能量为 $\sum_{n\ge1}2n\cdot n^{-3}=2\sum n^{-2}<\infty$，故属于导子定义域。而生成算子条件要求 $\sum(2n)^2 n^{-3}=4\sum n^{-1}<\infty$，此级数发散，故不属于生成算子定义域。

</div>

<div data-mb-solution="ch220-ex05-answer" data-mb-for="ch220-ex05">

**220.5 解。** 长度球有限，因此 $\xi_N$ 为群多项式。两项图范数平方之和为 $\sum_{\ell(g)>N}(1+\ell(g))|c_g|^2$。由于 $\xi$ 在导子定义域，该总级数收敛，去掉递增穷尽有限球后的尾部趋零。所以有限 Fourier 截断在图范数中收敛。

</div>

## 第二百二十一章

<div data-mb-solution="ch221-ex01-answer" data-mb-for="ch221-ex01">

**221.1 解。** 按群正交基，单位坐标的长度为零，不贡献能量，所以
$$
\mathcal E_t(x)=4\frac{1-e^{-t}}{t}+\frac{1-e^{-3t}}{t}.
$$
由指数差商极限，两项分别趋四与三，总能量为七。

</div>

<div data-mb-solution="ch221-ex02-answer" data-mb-for="ch221-ex02">

**221.2 解。** 对长度 $1,3,0$，归一化预解式 $\alpha=2$ 的特征值分别为 $2/3,2/5,1$。故 $\mathcal R_2(x)=\tfrac43\lambda_s-\tfrac25\lambda_q+3\,1$。不同非单位群酉元正交，故到标量的平方距离为 $16/9+4/25=(400+36)/225=436/225$。

</div>

<div data-mb-solution="ch221-ex03-answer" data-mb-for="ch221-ex03">

**221.3 解。** 对角项的谱值之差为零，两非对角项相等，故 (221.5) 给 $Q_\Psi(x)=\tfrac15(-1-2)^2=9/5$。裁剪后谱值变为 $0,1$，同一权重给 $Q_\Psi(f(x))=1/5$，能量按所求方向减少。

</div>

<div data-mb-solution="ch221-ex04-answer" data-mb-for="ch221-ex04">

**221.4 解。** $\lambda_s$ 为迹零、平方范数一的群酉元，$\xi$ 到标量的平方距离为 $\|3\lambda_s\|_2^2=9$。其能量为 $9\ell(s)+4\ell(1_W)=9$，因此 (221.8) 达到等号；常数项既由标量投影去掉，也因长度零不进入能量。

</div>

<div data-mb-solution="ch221-ex05-answer" data-mb-for="ch221-ex05">

**221.5 解。** $K_t$ 固定标量，故 $K_t\xi-P_0\xi=(K_t-P_0)(\xi-P_0\xi)$。用 (221.9) 的算子范数精确界得范数至多 $e^{-t}\cdot4$。若非标量部分为 $4\lambda_s$，因 $\ell(s)=1$，$K_t$ 将它乘以 $e^{-t}$，得到范数恰为 $4e^{-t}$。

</div>

## 第二百二十二章

<div data-mb-solution="ch222-ex01-answer" data-mb-for="ch222-ex01">

**222.1 解。** 小 $u$ 的被积因子满足 $1-e^{-us}\le us$，故忽略的小端积分至多 $s\int_0^\varepsilon u^{-\alpha}\,du=s\varepsilon^{1-\alpha}/(1-\alpha)$。大 $u$ 的因子至多为一，故忽略的大端积分至多 $\int_R^\infty u^{-1-\alpha}\,du=R^{-\alpha}/\alpha$。乘上 $C_\alpha^{-1}$ 后相加即得所要求的界。

</div>

<div data-mb-solution="ch222-ex02-answer" data-mb-for="ch222-ex02">

**222.2 解。** 两长度分别为一和四，所以平方根长度分别为一和二。由 (222.4) 得 $\Phi_{t,1/2}(x)=2e^{-t}\lambda_s+3e^{-2t}\lambda_q$。由 (222.5)，能量为 $4\cdot1+9\cdot2=22$。

</div>

<div data-mb-solution="ch222-ex03-answer" data-mb-for="ch222-ex03">

**222.3 解。** $\ell(g_n)=2n$，原系数平方和 $\sum n^{-3}$ 收敛。对 $L^{1/2}$ 自身的定义域，条件为 $\sum(2n)^1 n^{-3}=2\sum n^{-2}<\infty$，所以属于。对 $L$ 的定义域则要求 $\sum(2n)^2n^{-3}=4\sum n^{-1}<\infty$，实际发散，因此不属于。

</div>

<div data-mb-solution="ch222-ex04-answer" data-mb-for="ch222-ex04">

**222.4 解。** 单位坐标长度零，$s$ 的长度为一，任意正分数幂后仍为一。故能量是 $16$。半群作用给 $K_{t,\alpha}x=1+4e^{-t}\lambda_s$，而 $P_0x=1$，故平方范数距离为 $4e^{-t}$。

</div>

<div data-mb-solution="ch222-ex05-answer" data-mb-for="ch222-ex05">

**222.5 解。** 该项的对数为 $\log(4/3)+n\log3-t\sqrt{2n}$，除以 $n$ 后趋于严格正的 $\log3$，所以对数趋正无穷，原项亦趋无穷。仅位置子群词长为 $n$ 的这些无灯元素已经对迹平方半群的正特征值和贡献如此之大，故所有特征值之和必发散；正紧算子 $K_{t,1/2}$ 不是迹类。

</div>

## 第二百二十三章

<div data-mb-solution="ch223-ex01-answer" data-mb-for="ch223-ex01">

**223.1 解。** 长度零时只有空灯配置且位置在根，计一。长度一时只能亮根处的单灯且位置仍在根，计一。长度二时只有空灯配置而标记位置为四个相邻顶点之一，计四。长度三必为一边连接树加一盏亮灯，因为若树无边只能在单个根顶点上亮至多一灯，而树有两边时长度至少四。位置在根时，亮灯必须在四个相邻顶点之一以产生一条边，计四。位置不在根时，标记在四个相邻顶点之一，亮灯可以在根或同一标记顶点，计八。三次系数合计十二，故开头为 $1+z+4z^2+12z^3$。

</div>

<div data-mb-solution="ch223-ex02-answer" data-mb-for="ch223-ex02">

**223.2 解。** 由 (223.3)，$B=2\sum_{k\ge0}(1/4)^k=2/(1-1/4)=8/3$。标记路径长度至少三的项对应 $k\ge3$，其权重和是 $2(1/4)^3/(1-1/4)=1/24$。

</div>

<div data-mb-solution="ch223-ex03-answer" data-mb-for="ch223-ex03">

**223.3 解。** 导数等式为 $1-3k(z)F^2=0$，即 $k(z)F^3=F/3$，因此原根方程化为 $F-(1-z^2)-F/3=0$，得 $F=\tfrac32(1-z^2)>0$。代回导数等式，得 $3k(z)\tfrac94(1-z^2)^2=1$，即 $27z^2(1+z)(1-z^2)^2=4$。而 $J(z)=3k(z)F^2$，已经由导数方程得到 $J(z)=1$。

</div>

<div data-mb-solution="ch223-ex04-answer" data-mb-for="ch223-ex04">

**223.4 解。** $\rho(1/3)=27\cdot(1/9)\cdot(4/3)\cdot(8/9)^2=256/81<4$。$\rho(2/5)=27\cdot(4/25)\cdot(7/5)\cdot(21/25)^2=333396/78125>4$。由引理 223.4 的严格单调性，根介于两者之间。对 $-\log$ 取反向不等号得 $\log(5/2)<\theta<\log3$。

</div>

<div data-mb-solution="ch223-ex05-answer" data-mb-for="ch223-ex05">

**223.5 解。** 当 $p=1$，$pt=3\theta/4<\theta$，由 (223.8) 不为迹类。当 $p=2$，$pt=3\theta/2>\theta$，所以为 Hilbert–Schmidt 算子。对任意正 $t$，长度适当性使特征值趋零（仅有限个超过每个正阈值），故无论这些求和阈值如何，$K_t$ 都是紧算子。

</div>

## 第二百二十四章

<div data-mb-solution="ch224-ex01-answer" data-mb-for="ch224-ex01">

**224.1 解。** 由 (224.3) 两个算子分别为 $E_{ij}\otimes f$ 与 $E_{kl}\otimes h$。矩阵单位乘法给 $E_{ij}E_{kl}=\mathbf1_{\{j\}}(k)E_{il}$。若 $j=k$，乘积为 $E_{il}\otimes fh=u_i fh e_Au_l^*$；否则乘积为零。

</div>

<div data-mb-solution="ch224-ex02-answer" data-mb-for="ch224-ex02">

**224.2 解。** 每个对角函数均为 $\mathbf1_D$，积分为 $2/5$，共五块，所以半有限迹为 $5(2/5)=2$。有限角的归一迹要除以 $\operatorname{Tr}_{\mathcal B}(P_F)=5$，得到 $2/5$。

</div>

<div data-mb-solution="ch224-ex03-answer" data-mb-for="ch224-ex03">

**224.3 解。** (224.7) 给 $\operatorname{Tr}_{\mathcal B}(u_g e_A u_h^*)=\tau(u_h^*u_g)=\tau(u_{h^{-1}g})$。规范群迹在单位群指标为一、其余为零，故当 $g=h$ 时为一，否则为零。

</div>

<div data-mb-solution="ch224-ex04-answer" data-mb-for="ch224-ex04">

**224.4 解。** 不同群 Fourier 指标对应平方正交向量，故 $\tau(x^*x)=4+9\int_X\mathbf1_D\,d\mu=4+3=7$。由 (224.6)，基本构造中的 $xe_Ax^*$ 的迹也是七。

</div>

<div data-mb-solution="ch224-ex05-answer" data-mb-for="ch224-ex05">

**224.5 解。** 有限角是 $2n+1$ 个对角单位投影的和，每块迹一，故 $\operatorname{Tr}_{\mathcal B}(P_{F_n})=2n+1\to+\infty$。投影递增强趋于 $\mathcal B$ 的单位，正规性给 $\operatorname{Tr}_{\mathcal B}(1)=+\infty$。而原群测度空间的 $\tau$ 是归一迹，故 $\tau(1)=1$；这是两个不同定义和作用域的迹。

</div>

## 第二百二十五章

<div data-mb-solution="ch225-ex01-answer" data-mb-for="ch225-ex01">

**225.1 解。** $a$ 的对角矩阵项为 $\gamma_{k^{-1}}(a)$，于是 $aT=E_{ij}\otimes\gamma_{i^{-1}}(a)f$，$Ta=E_{ij}\otimes f\gamma_{j^{-1}}(a)$。若 $i\ne j$ 或 $i\notin F$，两个平均对角读数均为零。若 $i=j\in F$，读数分别为 $|F|^{-1}\int\gamma_{i^{-1}}(a)f$ 与 $|F|^{-1}\int f\gamma_{i^{-1}}(a)$，因为函数乘法交换，二者相等。

</div>

<div data-mb-solution="ch225-ex02-answer" data-mb-for="ch225-ex02">

**225.2 解。** 窗口与其平移的交集大小为 $n-2$，故对称差大小 $2n-2(n-2)=4$。边界比值为 $4/n$，误差至多 $3\cdot4/n=12/n$。

</div>

<div data-mb-solution="ch225-ex03-answer" data-mb-for="ch225-ex03">

**225.3 解。** 设 $z=x-x_0$，由于 $\omega$ 与 $x_0$ 中心交换，所求绝对值等于 $|\omega(zT)-\omega(Tz)|$。前后两项的绝对值分别不超过 $\|z\|_2\|T\|$，故两项和小于 $2(1/20)\cdot2=1/5$。

</div>

<div data-mb-solution="ch225-ex04-answer" data-mb-for="ch225-ex04">

**225.4 解。** 分解 $(m,n)=(m,0)+(0,n)$，故 $\widetilde f(m,n)=(-1)^m$。对 $s=(k,0)\in H$，有 $\widetilde f((m,n)-s)=(-1)^{m-k}$；在 $H$ 内先将 $f$ 左平移 $s$ 再扩展，所得也是 $f((m-k,0))=(-1)^{m-k}$，所以等变。

</div>

<div data-mb-solution="ch225-ex05-answer" data-mb-for="ch225-ex05">

**225.5 解。** $A$ 对应平凡子群，平凡群可和，故相对可和。$\langle a\rangle$ 是无限循环群，取整数区间为 Følner 集可见它可和。因此推论 225.5 适用于它，给其群代数及相应交叉积均相对于 $A$ 可和。整个交叉积对应 $H=F_2$，自由群不可和（定理 177.2），故由同一判据整个交叉积不相对于 $A$ 可和。

</div>

## 第二百二十六章

<div data-mb-solution="ch226-ex01-answer" data-mb-for="ch226-ex01">

**226.1 解。** 子群 $3\mathbb Z$ 包含指标 $0,3,6$ 而不含 $-1$，所以由 (226.1) 得 $E_Q(x)=h u_3+k u_6+1$。

</div>

<div data-mb-solution="ch226-ex02-answer" data-mb-for="ch226-ex02">

**226.2 解。** 在子群平方空间向量 $\xi$ 上，$u_1$ 左乘从第零块送到第一块，从第一块送到第二块，且都无额外子群系数；从第二块则送回第零块并左乘 $u_3$，因为 $1+2=3=0+3$。故
$$
u_1\ \longleftrightarrow\
\begin{pmatrix}0&0&u_3\\1&0&0\\0&1&0\end{pmatrix}.
$$
这也可用 (226.4) 逐项测试得到。

</div>

<div data-mb-solution="ch226-ex03-answer" data-mb-for="ch226-ex03">

**226.3 解。** 由 (226.5)，两因子为 $E_{ij}\otimes q_1$ 与 $E_{kl}\otimes q_2$。若 $j\ne k$，矩阵单位乘积为零；若 $j=k$，为 $E_{il}\otimes q_1q_2=u_{r_i}(q_1q_2)e_Qu_{r_l}^*$。系数按 $q_1$ 在前、$q_2$ 在后的次序相乘，不可因非交换而随意倒置。

</div>

<div data-mb-solution="ch226-ex04-answer" data-mb-for="ch226-ex04">

**226.4 解。** 三个不同群酉元平方正交且范数一，故 $\tau(x^*x)=4+1+1=6$。由 (226.7)，$\operatorname{Tr}_{\mathcal C}(xe_Qx^*)=6$。由于 $[\mathbb Z:3\mathbb Z]=3$，基本构造单位迹为三。

</div>

<div data-mb-solution="ch226-ex05-answer" data-mb-for="ch226-ex05">

**226.5 解。** 可选代表 $(0,n)$，$n\in\mathbb Z$，不同第二坐标给不同陪集，故指数无限。由 (226.7)，单位迹为 $+\infty$。Jones 投影恰为一个标准陪集坐标单位投影，其唯一非零对角项为 $1_Q$，迹为一。

</div>

## 第二百二十七章

<div data-mb-solution="ch227-ex01-answer" data-mb-for="ch227-ex01">

**227.1 解。** $G$ 为交换群，故对任意 $g$ 有 $gKg^{-1}=K$。$H\cap K$ 仅为单位元素，$H$ 无限，因此相应指数无穷。由定理 227.4，不存在所述有限矩阵交织。

</div>

<div data-mb-solution="ch227-ex02-answer" data-mb-for="ch227-ex02">

**227.2 解。** $H\cap K=2\mathbb Z\times\{0\}$，在 $H$ 中指数为二。轨道有代表 $(0,0),(1,0)$ 两个陪集。由定理 227.4，可取行 $v=2^{-1/2}(1,u_{(1,0)})$，且 $vv^*=\tfrac12(1+1)=1$。

</div>

<div data-mb-solution="ch227-ex03-answer" data-mb-for="ch227-ex03">

**227.3 解。** 在加法记号下 $\kappa(h,i)=h+r_i-r_{hi}$。左乘 $h$ 将零陪集送到一陪集，故 $\kappa(h,0)=(1,0)+(0,0)-(1,0)=(0,0)$；将一陪集送回零陪集，故 $\kappa(h,1)=(1,0)+(1,0)-(0,0)=(2,0)\in K$。由 (227.1) 与 (227.5)，矩阵为
$$
\theta(u_h)=\begin{pmatrix}0&u_{(2,0)}\\1&0\end{pmatrix}.
$$

</div>

<div data-mb-solution="ch227-ex04-answer" data-mb-for="ch227-ex04">

**227.4 解。** 对无限轨道任取 $n$ 个不同陪集，其对角迹和为 $nc\le5$，对每个 $n$ 成立，故 $c\le5/n\to0$，从而 $c=0$。若原元素为正，每个对角块亦为 $Q$ 内正元，由 $\tau_Q$ 的忠实性，其迹零意味着该对角块本身是零。

</div>

<div data-mb-solution="ch227-ex05-answer" data-mb-for="ch227-ex05">

**227.5 解。** 两个无限循环子群都可和，因此按推论 225.5，两交叉积都相对于 $A$ 可和。但交换化映射说明 $H\cap gKg^{-1}=\{e\}$ 对任意 $g$ 成立，$H$ 无限，所以指数无穷。由定理 227.4 不存在所述交织，说明两个条件不能互相代替。

</div>

## 第二百二十八章

<div data-mb-solution="ch228-ex01-answer" data-mb-for="ch228-ex01">

**228.1 解。** 对 $n\ge2$，平移 $-2$ 的对称差大小为四，平移 $1$ 为二。总边界比值为 $(4+2)/n=6/n$，趋于零。该作用只有一个无限轨道，却由 Følner 条件可和。

</div>

<div data-mb-solution="ch228-ex02-answer" data-mb-for="ch228-ex02">

**228.2 解。** 三点集合的均匀概率 $p(i)=1/3$ 在任意置换下不变，故对任何有限 $E$，$hp=p$ 对全部 $h\in E$，总 Reiter 误差为零。均匀平均 $m(f)=(f(1)+f(2)+f(3))/3$ 因同一原因是作用不变均值。

</div>

<div data-mb-solution="ch228-ex03-answer" data-mb-for="ch228-ex03">

**228.3 解。** 陪集空间恰有七个元素，左乘任意群元素均置换它们。于是 $m(f)=\tfrac17\sum_{i\in G/K}f(i)$ 为正归一不变均值。根据定义 $K$ 共可和；不需要 $K$ 正规或可和。

</div>

<div data-mb-solution="ch228-ex04-answer" data-mb-for="ch228-ex04">

**228.4 解。** $(g,n)K$ 对应第二坐标整数 $n$，因为同陪集正表示第二坐标相同。左乘 $(h,k)$ 使该指标变为 $n+k$。故选 $F_m=\{0,\ldots,m-1\}$，对固定 $(h,k)$，边界比值为 $2\min(|k|,m)/m\to0$。任意有限测试集上的这些非负比值之和同样趋零，所以该无限陪集作用可和。

</div>

<div data-mb-solution="ch228-ex05-answer" data-mb-for="ch228-ex05">

**228.5 解。** $K$ 同构于整数群，使用整数有限区间的 Følner 条件得 $K$ 可和。若它在 $F_2$ 中共可和，命题 228.4 将推出 $F_2$ 可和，与定理 177.2 的自由群不可和性矛盾。所以 $K$ 不共可和。

</div>

## 第二百二十九章

<div data-mb-solution="ch229-ex01-answer" data-mb-for="ch229-ex01">

**229.1 解。** 由命题 229.1，每个对角项的 $\tau_Q$ 读数都为 $\tau(x)=1/3$。四项平均为 $(4/3)/4=1/3$。一般有限窗口也是对同一读数取平均，因此不依赖陪集窗口的大小或选择。

</div>

<div data-mb-solution="ch229-ex02-answer" data-mb-for="ch229-ex02">

**229.2 解。** $G/K$ 恰含两个陪集，且 $H$ 左乘置换它们。取全体 $F$，对任何 $h\in H$ 有 $hF=F$，故边界比值为零。均匀平均为不变均值，因而由推论 229.5，$P_H$ 相对于 $P_K$ 可和。

</div>

<div data-mb-solution="ch229-ex03-answer" data-mb-for="ch229-ex03">

**229.3 解。** 陪集只由第二坐标标识，$h=(a,2)$ 在上面的作用是整数平移二。对于 $n\ge1$，窗口大小 $2n+1\ge3$，与平移窗口的交集大小 $2n-1$，对称差大小四。因此 (229.4) 且 $\|T\|\le1$ 给误差至多 $4/(2n+1)$，趋于零，与第一因子 $a$ 无关。

</div>

<div data-mb-solution="ch229-ex04-answer" data-mb-for="ch229-ex04">

**229.4 解。** $K$ 平凡，$G/K=G$。整个 $M$ 对应 $F_2$ 的左平移，作用不可和，所以依推论 229.5，$M$ 不相对于 $A$ 可和。子群 $\langle a\rangle$ 本身可和，作用在任意非空群集合上可和（第 228.1 节），故它的交叉积 $P_{\langle a\rangle}$ 相对于 $A$ 可和。

</div>

<div data-mb-solution="ch229-ex05-answer" data-mb-for="ch229-ex05">

**229.5 解。** 这里基子群 $K$ 同构于 $F_2$，所以不可和。但它正规且商群为 $\mathbb Z$，商群可和使 $K$ 共可和，依推论 229.6 得 $M$ 相对于 $P_K$ 可和。另一方面 $G$ 满射到不可和群 $F_2$，因此 $G$ 不可和（不变均值经商映射拉回函数后会推出商群可和）。由定理 213.4，原概率保测交叉积 $M$ 非内射。相对可和仅由此处陪集作用的可和性决定，不自动使任一组分或全群可和。

</div>

## 第二百三十章

<div data-mb-solution="ch230-ex01-answer" data-mb-for="ch230-ex01">

**230.1 解。** 不变向量在每个轨道上必须常值，且无限轨道只能是零常值才能平方可和。因此所有不变向量为 $c\mathbf1_O$（$c\in\mathbb C$），构成一维子空间。其单位基向量可选 $\mathbf1_O/\sqrt3$。

</div>

<div data-mb-solution="ch230-ex02-answer" data-mb-for="ch230-ex02">

**230.2 解。** $6+F=\{3,6,8\}$，与 $\{-3,0,2\}$ 不交。因此两指标函数内积为相交基数零。

</div>

<div data-mb-solution="ch230-ex03-answer" data-mb-for="ch230-ex03">

**230.3 解。** 乘积的群指标为 $(2,1)+(n,0)+(-3,4)=(n-1,5)$。它属于 $K$ 恰当 $n-1=0$，即 $n=1$。在此值时，期望保留整项 $f\,\gamma_{(3,1)}(b)u_{(0,5)}$；其他 $n$ 的期望均为零。

</div>

<div data-mb-solution="ch230-ex04-answer" data-mb-for="ch230-ex04">

**230.4 解。** 固定列的四个平方范数之和为一（式 (230.3)），如果每项均严格小于 $1/4$，则和严格小于一，矛盾。所以至少一项平方范数不小于 $1/4$，其范数不小于 $1/2$。

</div>

<div data-mb-solution="ch230-ex05-answer" data-mb-for="ch230-ex05">

**230.5 解。** 使用定理 230.4 证明中的乘法估计，并因有限和期望为零，
$$
\|E_Q(xu_hy)\|_2
\le2\|x-x_0\|_2+3\|y-y_0\|_2
<2/100+3/100=1/20 .
$$

</div>

## 第二百三十一章

<div data-mb-solution="ch231-ex01-answer" data-mb-for="ch231-ex01">

**231.1 解。** 由 (226.7)，$\operatorname{Tr}(xe_Qx^*)=2$、$\operatorname{Tr}(ye_Qy^*)=3$，故 $\operatorname{Tr}(T_D)=5$。$T_D$ 有界且正，因此 $T_D^2\le\|T_D\| T_D$，施加基本构造迹得 $\operatorname{Tr}(T_D^2)\le5\|T_D\|<\infty$，即在平方空间中。

</div>

<div data-mb-solution="ch231-ex02-answer" data-mb-for="ch231-ex02">

**231.2 解。** $T_D=e_Q$，式 (231.3) 变为 $\langle e_Q,u e_Qu^*\rangle_{2,\operatorname{Tr}}=\|E_Q(u)\|_2^2$。若 $u\in U(Q)$，期望固定 $u$ 且其为酉，因此该值为 $\|u\|_2^2=\tau(1)=1$。

</div>

<div data-mb-solution="ch231-ex03-answer" data-mb-for="ch231-ex03">

**231.3 解。** 谱演算给 $\tfrac14 p\le S^2$，因此 $\operatorname{Tr}(p)\le4\operatorname{Tr}(S^2)=28$，为有限迹。

</div>

<div data-mb-solution="ch231-ex04-answer" data-mb-for="ch231-ex04">

**231.4 解。** 因 $p$ 为投影，$\|p\|_{2,\operatorname{Tr}}=\sqrt{\operatorname{Tr}(p)}=2$，而有限角压缩使 $\|T\|_{2,\operatorname{Tr}}\le2$。故对每个酉元 $u$，内积差的绝对值不超过 $\|p-T\|_{2,\operatorname{Tr}}(\|p\|_{2,\operatorname{Tr}}+\|T\|_{2,\operatorname{Tr}})\le(1/10)\cdot4=2/5$。

</div>

<div data-mb-solution="ch231-ex05-answer" data-mb-for="ch231-ex05">

**231.5 解。** 选择 $v_n$ 时，有限测试条件要求 $\sum_{r,s\le n}\|E_Q(x_r^*v_nx_s)\|_2^2<1/n$。所有项非负，所以每个选中的固定 $(i,j)$ 项自身平方也严格小于 $1/n$，取非负平方根即得 $\|E_Q(x_i^*v_n x_j)\|_2<1/\sqrt n$，从而趋于零。

</div>

## 第二百三十二章

<div data-mb-solution="ch232-ex01-answer" data-mb-for="ch232-ex01">

**232.1 解。** 由 (232.2)，迹为 $12\cdot(1/4)=3$。

</div>

<div data-mb-solution="ch232-ex02-answer" data-mb-for="ch232-ex02">

**232.2 解。** 根据 (232.4)，$20\tau_Q(1-q_{20})\le\operatorname{Tr}(p)\le3$，所以其上界为 $3/20$。

</div>

<div data-mb-solution="ch232-ex03-answer" data-mb-for="ch232-ex03">

**232.3 解。** 当 $m=5$，$m>\operatorname{Tr}(p)=4.25$，由推论 232.3 保证所求次等价。若 $m=4$，假设 $p\precsim P_{F_m}$，则次等价的迹单调性会迫使 $17/4\le\operatorname{Tr}(P_{F_m})=4$，矛盾，故此时次等价不成立。

</div>

<div data-mb-solution="ch232-ex04-answer" data-mb-for="ch232-ex04">

**232.4 解。** $\theta$ 为星同态且 $\theta(1)=q$，所以 $\theta(u)^*\theta(u)=\theta(u^*u)=q$，同理 $\theta(u)\theta(u)^*=\theta(uu^*)=q$。它是在 $qM_m(Q)q$ 内的酉元，而不需要是全 $M_m(Q)$ 的酉元。

</div>

<div data-mb-solution="ch232-ex05-answer" data-mb-for="ch232-ex05">

**232.5 解。** 对行 $\xi=(\xi_1,\xi_2)$，右乘该投影得到 $(\xi_1,0)$。等式 $\xi q=\xi$ 强制 $\xi_2=0$，而整个行非零，故 $\xi_1\ne0$。

</div>

## 第二百三十三章

<div data-mb-solution="ch233-ex01-answer" data-mb-for="ch233-ex01">

**233.1 解。** $\xi^*\xi=\operatorname{diag}(9,0)$，所以 $|\xi|=\operatorname{diag}(3,0)$。取 $w=(1,0)$，则 $w|\xi|=(3,0)=\xi$，且 $w^*w=\operatorname{diag}(1,0)$ 正为 $|\xi|$ 的支撑投影，故为极分解中的部分等距。直接计算 $wq=w$。

</div>

<div data-mb-solution="ch233-ex02-answer" data-mb-for="ch233-ex02">

**233.2 解。** 因 $u_0=qu_0q$，且角内酉关系为 $u_0^*u_0=q=u_0u_0^*$，将 $u_0$ 与 $1_m-q$ 相乘的交叉项均为零。所以补全元的伴随乘自身为 $q+(1_m-q)=1_m$，自身乘伴随也为单位，故为酉。

</div>

<div data-mb-solution="ch233-ex03-answer" data-mb-for="ch233-ex03">

**233.3 解。** $(XU)^*(XU)=U^*|X|^2U$，唯一正平方根为 $U^*|X|U$。并且 $(WU)(U^*|X|U)=W|X|U=XU$，初支撑 $(WU)^*WU=U^*W^*WU$ 恰等于该正平方根的支撑，故为极分解。平方可积隶属算子情形使用闭算子极分解、酉共轭保持模的谱演算及可测算子代数乘积与有界乘法相容，因此相同等式继续成立。

</div>

<div data-mb-solution="ch233-ex04-answer" data-mb-for="ch233-ex04">

**233.4 解。** 命题 233.3 中构造 $Y=(w_1e_Q,\ldots,w_8e_Q)$，其闭值域投影 $p$ 与 $P$ 交换，且行极分解初始支撑不超过八个 $e_Q$ 的对角和。因此 $\operatorname{Tr}(p)\le8\operatorname{Tr}(e_Q)=8$。由于 $w$ 非零、$e_Q\Omega=\Omega$ 且 $\tau$ 忠实，$Y\ne0$，所以 $p\ne0$。半有限迹忠实，非零正投影不可能迹零，故其迹严格正。

</div>

<div data-mb-solution="ch233-ex05-answer" data-mb-for="ch233-ex05">

**233.5 解。** 若 $a^n=g b^k g^{-1}$，在交换化 $\mathbb Z^2$ 中得到 $(n,0)=(0,k)$，故 $n=k=0$。因此 $\langle a\rangle\cap g\langle b\rangle g^{-1}=\{e\}$ 对所有 $g$ 成立，在无限循环子群 $\langle a\rangle$ 中指数无穷。由推论 233.5，不存在所述有限角交织。根据定理 233.4 的否定条件等价，存在相对混合酉元序列（亦可用定理 230.4 直接选择群酉元）。

</div>

## 第二百三十四章

<div data-mb-solution="ch234-ex01-answer" data-mb-for="ch234-ex01">

**234.1 解。** $\mathsf T_{1/2}(3w_S-2w_R)=\tfrac34 w_S-\tfrac18 w_R$。若 $S\ne R$，两基向量正交且范数一，平方范数平方为 $9/16+1/64=37/64$。

</div>

<div data-mb-solution="ch234-ex02-answer" data-mb-for="ch234-ex02">

**234.2 解。** 噪声后函数为 $2+\tfrac12\varepsilon$，实系数的精确四次矩给 $2^4+6(2^2)(1/2)^2+(1/2)^4=16+6+1/16=353/16$。原函数平方范数平方为 $2^2+1=5$，四次幂为 $25=400/16$，大于噪声后的四次矩。

</div>

<div data-mb-solution="ch234-ex03-answer" data-mb-for="ch234-ex03">

**234.3 解。** $\rho=1$ 时噪声映射是恒等。$f$ 的四次矩为 $1+6/4+1/16=41/16$，而平方范数的四次幂为 $(1+1/4)^2=25/16$。前者严格较大，故收缩失败。

</div>

<div data-mb-solution="ch234-ex04-answer" data-mb-for="ch234-ex04">

**234.4 解。** 展开得 $f=1+w_{\{h\}}+w_{\{k\}}+w_{\{h,k\}}$，由 (234.3)，$\mathsf T_\rho f=1+\rho w_{\{h\}}+\rho w_{\{k\}}+\rho^2 w_{\{h,k\}}$。四个原基向量彼此正交，故 $\|f\|_2^2=4$，平方范数为二。

</div>

<div data-mb-solution="ch234-ex05-answer" data-mb-for="ch234-ex05">

**234.5 解。** 计数能量为 $0\cdot4+1\cdot9+2\cdot1=11$。到标量部分的平方距离为 $9+1=10$，确实不超过能量。若只保留单坐标非标量部分，则两边会相等，说明统一 Poincaré 常数不能减小。

</div>

## 第二百三十五章

<div data-mb-solution="ch235-ex01-answer" data-mb-for="ch235-ex01">

**235.1 解。** 相邻三组状态的配置差大小分别为 $|S_p\triangle S_q|=1$、$|S_q\triangle S_r|=1$、$|S_p\triangle S_r|=2$。因此矩阵为
$$
\begin{pmatrix}
1&\rho&\rho^2\\
\rho&1&\rho\\
\rho^2&\rho&1
\end{pmatrix}.
$$
它不依赖各状态的位置成分，按命题 235.1 为正半定。

</div>

<div data-mb-solution="ch235-ex02-answer" data-mb-for="ch235-ex02">

**235.2 解。** 期望只保留空配置，故 $\mathcal E_B(x)=2u_a$。另外两基向量正交单位，除去期望后的平方距离为 $9+1=10$。配置能量为 $4\cdot0+9\cdot1+1\cdot2=11$，满足相对 Poincaré 不等式。

</div>

<div data-mb-solution="ch235-ex03-answer" data-mb-for="ch235-ex03">

**235.3 解。** 空配置项 $u_h$ 被期望和噪声同时固定，单灯配置项在 $\Psi_\rho$ 下乘 $1/3$ 而期望为零，所以差为 $\tfrac23 w_{\{e\}}u_g$，平方范数为 $2/3$。原非空配置部分的范数为二，乘 $\rho$ 后恰为 $2/3$，达到相对范数估计。

</div>

<div data-mb-solution="ch235-ex04-answer" data-mb-for="ch235-ex04">

**235.4 解。** 投影的平方与四次幂均为自身，故 $\|p\|_2=(1/16)^{1/2}=1/4$，$\|p\|_4=(1/16)^{1/4}=1/2$。$p$ 属于位置群代数，所以 $\Psi_\rho(p)=p$，所求比例恰为二。

</div>

<div data-mb-solution="ch235-ex05-answer" data-mb-for="ch235-ex05">

**235.5 解。** 对 $p$，最小连接树有一边且一盏亮灯，故墙长 $\ell(p)=3$、配置长 $|S_p|=1$，复合特征值 $e^{-t(3+c)}$。对 $q$，位置路径两边且无灯，故 $\ell(q)=4$、配置长度零，复合特征值 $e^{-4t}$。位置贡献不会因增加配置噪声而改变。

</div>

## 第二百三十六章

<div data-mb-solution="ch236-ex01-answer" data-mb-for="ch236-ex01">

**236.1 解。** $f^2$ 两值为 $0,2$，积分为一，故熵为 $\tfrac12(0+2\log2)=\log2$。能量由 (236.4) 为 $(\sqrt2-0)^2/4=1/2$，右侧的两倍为一。$\log2<1$，验证不等式。

</div>

<div data-mb-solution="ch236-ex02-answer" data-mb-for="ch236-ex02">

**236.2 解。** 两项都含 $h$，故第 $h$ 坐标平均送它们到零，能量项为 $4+1=5$。第 $k$ 坐标平均仅去掉 $w_{\{h,k\}}$，其能量项为一。其他坐标不贡献，总能量六，与 (236.2) 的 $1\cdot4+2\cdot1=6$ 一致。

</div>

<div data-mb-solution="ch236-ex03-answer" data-mb-for="ch236-ex03">

**236.3 解。** 由于独立乘积积分 $\int F=1$，可展开 $\log(F_1F_2)=\log F_1+\log F_2$ 于正值区域，零值处按熵约定处理。所以
$$
\int F_1F_2\log(F_1F_2)
=\left(\int F_1\log F_1\right)\left(\int F_2\right)
+\left(\int F_1\right)\left(\int F_2\log F_2\right).
$$
两积分均为一的归一化即给两个熵之和。

</div>

<div data-mb-solution="ch236-ex04-answer" data-mb-for="ch236-ex04">

**236.4 解。** 令 $m=\int F$，则 $\int cF=cm$。由 (236.1)，被积函数 $cF\log(cF/(cm))$ 恰为 $c F\log(F/m)$，求积分即得；若熵无穷，因 $c>0$，同样在扩展值意义下成立。

</div>

<div data-mb-solution="ch236-ex05-answer" data-mb-for="ch236-ex05">

**236.5 解。** 两点取值为 $1+t,1-t$，所以 $m=((1+t)^2+(1-t)^2)/2=1+t^2$，能量为 $(2t)^2/4=t^2$。概率差为 $|p-q|=((1+t)^2-(1-t)^2)/(2m)=2t/(1+t^2)$。熵等于 $mL(2t/m)=(1+t^2)(\tfrac12(2t/m)^2+o(t^2))=2t^2+o(t^2)$。除以能量 $t^2$ 后趋二，给常数最优性的必要下界。

</div>

## 第二百三十七章

<div data-mb-solution="ch237-ex01-answer" data-mb-for="ch237-ex01">

**237.1 解。** 单坐标耗散为 $\tfrac14(4^2-1^2)(4-1)=45/4$。$u^{3/2}$ 取值 $1,8$，能量为 $(8-1)^2/4=49/4$。系数 $4(p-1)/p^2=8/9$，乘该能量为 $98/9$；确有 $45/4\ge98/9$，因为 $405\ge392$。

</div>

<div data-mb-solution="ch237-ex02-answer" data-mb-for="ch237-ex02">

**237.2 解。** 公式 (237.9) 给 $t_*=\tfrac12\log((9-1)/(3-1))=\tfrac12\log4=\log2$。允许的最大 $\rho=e^{-t_*}=1/2$，也等于 $\sqrt{(3-1)/(9-1)}$。

</div>

<div data-mb-solution="ch237-ex03-answer" data-mb-for="ch237-ex03">

**237.3 解。** $e^{2t}=2$，所以 $p(t)=1+(5/2-1)\cdot2=4$。噪声保留 $\rho=1/\sqrt2$，平方为 $1/2$；而起点与终点比值 $(p_0-1)/(p(t)-1)=(3/2)/3=1/2$。二者相等，确为尖锐曲线上的时间与指数。

</div>

<div data-mb-solution="ch237-ex04-answer" data-mb-for="ch237-ex04">

**237.4 解。** 必要条件是 $\rho^2\le(p-1)/(q-1)=1/4$，但 $(3/5)^2=9/25>1/4$，故不等式并非恒成立。更直接地取单坐标 $f_s=1+s\varepsilon$，二阶差系数为 $\tfrac12((p-1)-(q-1)\rho^2)=\tfrac12(1-36/25)=-11/50<0$，故充分小的 $s>0$ 就使原 $L^2$ 范数严格小于噪声后的 $L^5$ 范数。

</div>

<div data-mb-solution="ch237-ex05-answer" data-mb-for="ch237-ex05">

**237.5 解。** 两时间之和为
$$
\frac12\log\frac{q-1}{p-1}+\frac12\log\frac{r-1}{q-1}
=\frac12\log\frac{r-1}{p-1},
$$
正是从 $p$ 到 $r$ 的最短时间。对应的两个噪声参数 $\sqrt{(p-1)/(q-1)}$ 与 $\sqrt{(q-1)/(r-1)}$ 相乘为 $\sqrt{(p-1)/(r-1)}$，而噪声复合的参数恰按 (234.4) 相乘，所以两阶段在最短时间相加后仍保持尖锐参数。

</div>

## 第二百三十八章

<div data-mb-solution="ch238-ex01-answer" data-mb-for="ch238-ex01">

**238.1 解。** 平移一个单位后的对称差大小为二，平移 $-2$ 后大小为四，所以归一窗口向量位移平方分别为 $2/4=1/2$ 与 $4/4=1$。

</div>

<div data-mb-solution="ch238-ex02-answer" data-mb-for="ch238-ex02">

**238.2 解。** 在 $F$ 上，重新归一化增加总概率 $1-p(F)=1/10$；在补集删除原概率同为 $1/10$，故 $\ell^1$ 距离为 $1/5$。由定理 238.1 中的三角估计，平移误差增加至多 $2\|p_F-p\|_1=2/5$。

</div>

<div data-mb-solution="ch238-ex03-answer" data-mb-for="ch238-ex03">

**238.3 解。** 恰好偶数平移保持 $S$，故 $K_S=\{0,2,4\}$ 有三元素，轨道大小为 $6/3=2$。在准正规表示中的两个陪集向量 $\delta_{K_S}$、$\delta_{1+K_S}$ 经嵌入分别送到 $(\delta_0+\delta_2+\delta_4)/\sqrt3$ 与 $(\delta_1+\delta_3+\delta_5)/\sqrt3$。

</div>

<div data-mb-solution="ch238-ex04-answer" data-mb-for="ch238-ex04">

**238.4 解。** 由 (238.4)，五个非负边界测度之和至少 $\kappa(1/2)(1-1/2)=\kappa/4$。若每项均小于 $\kappa/20$，则和小于 $5\kappa/20=\kappa/4$，矛盾。故至少一项满足所求下界。

</div>

<div data-mb-solution="ch238-ex05-answer" data-mb-for="ch238-ex05">

**238.5 解。** 单点 Walsh 函数彼此正交、范数一、均值零，而且 $\gamma_h w_{\{g\}}=w_{\{hg\}}$，因此闭张成不变，并通过 $\delta_g\mapsto w_{\{g\}}$ 与左正规表示酉等价。若 $G$ 可和，定理 238.1 表明左正规空间无有限测试正谱隙；把这类单位近似不变向量送入该单点 Walsh 子空间，便排除整个零均值 Koopman 空间的统一正谱隙。

</div>

## 第二百三十九章

<div data-mb-solution="ch239-ex01-answer" data-mb-for="ch239-ex01">

**239.1 解。** 三个符号和的可能值为 $-3,-1,1,3$，对应正符号数 $0,1,2,3$。八种等概率配置中，相应计数为 $1,3,3,1$，故概率依次为 $1/8,3/8,3/8,1/8$。正和事件概率 $3/8+1/8=1/2$。

</div>

<div data-mb-solution="ch239-ex02-answer" data-mb-for="ch239-ex02">

**239.2 解。** 删除一个点后 $|F|=99$，而 $|gF\triangle F|\le |gD\triangle D|+2\le6$，故边界比值不超过 $6/99=2/33$。

</div>

<div data-mb-solution="ch239-ex03-answer" data-mb-for="ch239-ex03">

**239.3 解。** 公共坐标相消，各窗口仅余 $r$ 个独占坐标，两侧互不交。均值零、方差一的独立符号共 $2r$ 个，前后符号系数分别为 $+1,-1$，平方均一，故差和方差为 $2r=|F\triangle F'|$。

</div>

<div data-mb-solution="ch239-ex04-answer" data-mb-for="ch239-ex04">

**239.4 解。** 代入得
$$
\mu(gD_F\triangle D_F)
\le 2\sqrt2\,N^{-1/4}+\sqrt{2/N}+
\frac{N^{-3/4}}{N^{-1/2}}
=(2\sqrt2+1)N^{-1/4}+\sqrt{2/N}.
$$
此上界随 $N\to\infty$ 趋零。

</div>

<div data-mb-solution="ch239-ex05-answer" data-mb-for="ch239-ex05">

**239.5 解。** 因 $p_n=p_n^*=p_n^2$，有 $v_n^*v_n=(2p_n-1)^2=1$；规范迹 $\tau(v_n)=2\mu(D_n)-1=0$。交换子 $[u_g,v_n]=2[u_g,p_n]$，故平方范数平方为 $4\|[u_g,p_n]\|_2^2=4\mu(gD_n\triangle D_n)\to0$。正文已将这一近交换性质推广到所有原代数元素，所以这样的迹零自伴酉元序列给 Gamma 性质。

</div>
