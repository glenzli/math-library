# 第二十四章　Bockstein 挠链接配对与边界交叉矩阵

挠同调群的有限阿贝尔群结构未必能够确定闭定向流形的挠链接配对。本章利用有理数模整数系数的 Bockstein 连接同态构造上述配对，证明它的完美性及分次交换符号。对满足给定同调条件的紧定向四维流形，进一步建立边界链接配对的负逆矩阵公式，并在圆盘丛的边界族中计算定向反转的影响。

## 24.1　取值于 $\mathbb Q/\mathbb Z$ 的挠链接配对

设 $X$ 是连通、闭且定向的有限组合 $n$ 流形，$[X]$ 为整数基本类。记 $\operatorname{Tor}H^p(X;\mathbb Z)$ 为整数上同调中的挠子群，令 $p+q=n+1$，其中 $1\le p,q\le n$。系数列
$$
0\longrightarrow\mathbb Z\longrightarrow\mathbb Q
 \longrightarrow\mathbb Q/\mathbb Z\longrightarrow 0
$$
逐次给出奇异上链的短正合列：因可对每个奇异单形独立选择有理数值的提升。其连接同态记为 $\beta:H^{p-1}(X;\mathbb Q/\mathbb Z)\to H^p(X;\mathbb Z)$。在有限胞腔上链复形中取张量积 $\mathbb Q$ 与取上同调可交换，因为阿贝尔群的有理化为正合函子；具体地，有限多个坐标的分母可同时消去。因此整数上同调到有理上同调的自然同态之核恰是挠子群。由长正合列可知 $\beta$ 其像恰为该挠子群。

对 $a\in\operatorname{Tor}H^p(X;\mathbb Z)$、$b\in\operatorname{Tor}H^q(X;\mathbb Z)$，选 $\widetilde a$ 使 $\beta\widetilde a=a$，定义
$$
\lambda_X(a,b)=\langle\widetilde a\smile b,[X]\rangle\in\mathbb Q/\mathbb Z .
\tag{24.1}
$$
该定义仅使用系数乘法 $\mathbb Q/\mathbb Z\times\mathbb Z\to\mathbb Q/\mathbb Z$；不要求 $\mathbb Q/\mathbb Z$ 具有环结构。显式地，若整数上闭链 $A,B$ 代表 $a,b$，$z_X$ 是表示 $[X]$ 的整数循环，并且有 $\delta U=mA$（$m>0$，$U$ 为整数上链），则 $U/m$ 模整数化后为上闭链，连接同态下的像为 $a$。此时
$$
\lambda_X(a,b)=\frac{\langle U\smile B,z_X\rangle}{m}\pmod{\mathbb Z}.
\tag{24.2}
$$
式中可用任意这样的 $z_X$；$\delta((U/m)\smile B)=A\smile B$ 是整数上链，更换基本循环仅使有理求值相差整数。

若更换 $\beta$ 的原像，则二者之差来自 $H^{p-1}(X;\mathbb Q)$。这一差与 $b$ 的乘积是由与 $b$ 的有理系数像取杯积后再模整数化给出，而 $b$ 的有理像为零。因此 (24.1) 不依赖原像，双线性由系数同态和杯积的线性性得到。若 $a,b$ 的阶分别为 $m_a,m_b$，则两个阶均消去 $\lambda_X(a,b)$，所以它的阶整除 $\gcd(m_a,m_b)$。特别地，阶数互素的挠类配对值为零。

## 24.2　完美性及分次交换符号

**定理 24.1（挠链接配对）。** (24.1) 是有限群的完美配对，即左因子同构于右因子到 $\mathbb Q/\mathbb Z$ 的同态群，反之也成立；其交换符号为
$$
\lambda_X(a,b)=(-1)^{pq}\lambda_X(b,a).
\tag{24.3}
$$

**证明。** 先证明配对的完美性。对 $E=\mathbb Q$ 或 $\mathbb Q/\mathbb Z$，上链求值给出
$$
H^{p-1}(X;E)\ \cong\ \operatorname{Hom}_{\mathbb Z}(H_{p-1}(X;\mathbb Z),E).
$$
可从第八章的泛系数式得到，亦可从有限胞腔链复形直接证明。一个定义在循环群上的同态若在边界子群上为零，便是 $H_{p-1}$ 上的同态。它可延拓到全链群，因为链群对闭链群的商是一个自由边界群，故循环群为直和因子；所得上链为上闭链。若一个上闭链在循环上为零，它通过边界同态分解为低一次链群的边界子群上的同态。将有限秩自由阿贝尔群的子群上的同态延拓至全群，在 Smith 标准形的基下只需解各个 $d\,y=x$；两个 $E$ 都可除，故该上闭链是一个上边界。该比较映射由闭链求值诱导，与选取延拓的方式无关。

写 $T=\operatorname{Tor}H_{p-1}(X;\mathbb Z)$。在上式的求值模型中，$H^{p-1}(X;\mathbb Q)$ 的像正是那些在 $T$ 上为零的 $\mathbb Q/\mathbb Z$ 字符：一个包含由有理数群无挠性得到；逆包含通过在自由商的各基元上选取有理提升得到。$T$ 上的任意字符均可延拓至 $H_{p-1}$，因为后者是 $T$ 与一个自由阿贝尔群的直和。因此 $\beta$ 给出 $\operatorname{Tor}H^p(X;\mathbb Z)$ 与 $\operatorname{Hom}(T,\mathbb Q/\mathbb Z)$ 的识别。

由第九章的整数帽积对偶，$b\frown[X]$ 遍历 $T$ 中的全部元素。第八章的分次交换证明来自整数链对角的交换同伦，因此也允许先交换这两种系数的张量因子，再分别用整数相乘：
$$
\langle\widetilde a\smile b,[X]\rangle
=(-1)^{(p-1)q}\langle\widetilde a,b\frown[X]\rangle .
$$
固定的整体符号不影响与同态群的同构，故左因子与右因子的字符群同构。有限阿贝尔群的每个 $\mathbb Z/d$ 因子都有 $d$ 个字符，并且每个非零元素均有取值非零的字符；由直和分解同样得到右侧完美。

**对称性的证明。** 取有理上链 $U_0,V_0$ 满足 $\delta U_0=A,\delta V_0=B$（例如分别除以一个消灭其整类的正整数）。对基本循环求值，Leibniz 公式给
$$
0=\langle\delta(U_0\smile V_0),[X]\rangle
=\langle A\smile V_0,[X]\rangle
 +(-1)^{p-1}\langle U_0\smile B,[X]\rangle.
$$
约化模整数后，$V_0$ 成为上闭链，得以把 $A$ 和 $V_0$ 按次数 $p$、$q-1$ 交换。于是总符号是 $(-1)^p(-1)^{p(q-1)}=(-1)^{pq}$。注意不能在有理上链等式中直接交换未闭的上链；先约化，再用上同调的交换性，才得到 (24.3)。

## 24.3　边界配对的负逆矩阵公式

下面取 $W$ 为紧定向四维流形，$X=\partial W$ 连通，取外法向在前的边界定向，设给定有限组合三角剖分。假设 $H^2(W,X;\mathbb Z)$ 及 $H^2(W;\mathbb Z)$ 自由同秩，有一对互为求值对偶的基 $t_1,\ldots,t_d$ 与 $h_1,\ldots,h_d$；也就是 $\langle t_i\smile h_j,[W,X]\rangle=\delta_{ij}$。设 $H^3(W,X;\mathbb Z)=0$，且 $j:H^2(W,X;\mathbb Z)\to H^2(W;\mathbb Z)$ 在这些基下的矩阵 $Q$ 有非零行列式，即 $j(t_i)=\sum_j Q_{ji}h_j$。这里行索引取绝对上同调坐标，列索引取相对来源；借助配对，$Q_{ji}$ 也是 $\langle t_j\smile j(t_i),[W,X]\rangle$。两个二次类杯积的交换符号为正，故 $Q$ 对称。

**命题 24.2（负逆矩阵公式）。** 限制到边界把 $H^2(X;\mathbb Z)$ 识别为 $\mathbb Z^d/Q\mathbb Z^d$。若 $u,v$ 为绝对上同调基下的两个整数列向量，则
$$
\lambda_X(\overline u,\overline v)=-u^{\mathsf T}Q^{-1}v\pmod{\mathbb Z}.
\tag{24.4}
$$

**证明。** 由空间对的上同调长正合列和 $H^3(W,X;\mathbb Z)=0$，得到上述商群；矩阵的行列式非零，故此商群为有限挠群。取绝对整数上闭链 $A,B$ 代表 $u,v$，相对整数上闭链 $T_i$ 代表 $t_i$，并把它们看成在边界上为零的绝对上链。令 $c=Q^{-1}u$。有理上闭链 $A-\sum_i c_i T_i$ 的类为零，故有有理系数的一个一上链 $V$ 满足
$$
\delta V=A-\sum_i c_i T_i .
$$
限制于 $X$ 后得到 $\delta(V|_X)=A|_X$，所以 $V|_X$ 模整数化后为 $\overline u$ 的所需 Bockstein 原像。

取整数相对基本链 $z$，其边界是代表 $[X]$ 的循环（这也可直接把 $W$ 的有向顶单纯形相加，内部面抵消）。因此
$$
\begin{aligned}
\langle V|_X\smile B|_X,\partial z\rangle
 &=\langle\delta(V\smile B),z\rangle\\
 &=\langle A\smile B,z\rangle
   -\sum_i c_i\langle T_i\smile B,z\rangle .
\end{aligned}
$$
第一项为整数，第二项中的每个求值正是 $v_i$。模去整数后得到 $-c^{\mathsf T}v$，即 (24.4)。负号由绝对类与相对类的差及边界求值的链级等式确定。更换 $u$ 或 $v$ 的整数代表只使该值相差整数，因为代表的差属于 $Q\mathbb Z^d$，该差经逆矩阵约去 $Q$。

## 24.4　二平面丛圆周束的链接配对

取 $W=D(E)$ 为 $S^2$ 上定向实二平面丛 $E$ 的单位圆盘丛，$X=S(E)$，底面和圆盘纤维的方向给出 $W$ 的方向。这里用 [Hatcher《Vector Bundles and K-Theory》§3.2 的整数 Thom 同构和 Euler 类定义](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf#page=91)：若 $t$ 是在每个定向纤维盘上取值 $1$ 的 Thom 类，忘掉相对条件后，它相当于底面 Euler 类的拉回。定义 $e$ 为 Euler 类在 $[S^2]$ 上的求值。若 $h$ 是底面二次生成元的拉回，则 $j(t)=eh$，且 $H^3(W,X;\mathbb Z)\cong H^1(S^2;\mathbb Z)=0$。配对 $\langle t\smile h,[W,X]\rangle=1$：可将底面生成元选成来自一点局部定向的类，再在一个平凡化圆盘内求值，底面和纤维两个局部生成元的杯积给出总空间的局部定向。

当 $e\ne0$，用 $Q=(e)$ 即得 $H^2(X;\mathbb Z)=\mathbb Z/|e|$，且其自然生成元的自配对是 $-1/e$ 模整数。取 $e=3$ 时该值为 $2/3$；反转同一个边界的方向，则变成 $1/3$。该三阶循环群的生成元只能取原生成元或其负元，而自配对在这一变换下不变。因此两种定向下的配对不同，而不能由更换生成元识别。若 $e=0$，不使用命题 24.2 的非奇异矩阵假设；由空间对的上同调长正合列及前述 $H^3(W,X;\mathbb Z)=0$，仍有 $H^2(X;\mathbb Z)\cong\operatorname{coker}(j)$，且此时 $j$ 为零映射，故商群为 $\mathbb Z$，挠配对没有非零输入。逆矩阵公式在此时不适用，不能计算 $1/e$。

## 习题

[查看本章题解](SOLUTIONS.md#第二十四章)

<div data-mb-exercise="ch24-ex01">

**练习 24.1。** 设 $H_{p-1}(X;\mathbb Z)=\mathbb Z\oplus\mathbb Z/4\oplus\mathbb Z/6$，一个 Bockstein 原像的字符在三个给定生成元上的值分别为 $1/7,1/4,1/3$ 模整数。问其 Bockstein 像的阶。若 $b\frown[X]$ 是两个挠生成元分别取 $3$ 倍与 $2$ 倍的和，求 $\lambda_X(a,b)$，把次数导致的符号写出。

</div>

<div data-mb-exercise="ch24-ex02">

**练习 24.2。** 若 $p=q$ 为奇数，证明每个自配对都被 $2$ 杀掉，且挠群的任意奇数阶元素的自配对为零。再证明这个挠群不可能是一个非平凡的奇数阶循环群。

</div>

<div data-mb-exercise="ch24-ex03">

**练习 24.3。** 在命题 24.2 的条件下设 $Q=\begin{pmatrix}2&1\\1&2\end{pmatrix}$。给出商群的一个生成元，算出其自配对及另一个标准基元与它的配对。在选定生成元下写出全部配对的公式。

</div>

<div data-mb-exercise="ch24-ex04">

**练习 24.4。** 对 $e=8$ 的圆盘丛边界，令 $x$ 为二次挠群的自然生成元。计算 $\lambda_X(2x,3x)$ 以及子群 $\langle 2x\rangle$ 的正交补。这个子群上的限制配对是否完美？

</div>

<div data-mb-exercise="ch24-ex05">

**练习 24.5。** 在命题 24.2 的代数模型中，说明将 $Q$ 换成与它分块对角的 $Q\oplus (1)$，既不改变挠群，也不改变链接配对。再说明从任意整数对称且有非零行列式的 $Q$ 出发，公式 (24.4) 在其商群上必非退化；这一步不应假定 $Q$ 来自某个流形。

</div>
