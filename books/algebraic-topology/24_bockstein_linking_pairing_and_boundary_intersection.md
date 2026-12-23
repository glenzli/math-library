# 第二十四章　整数上同调的挠元之间也能配对

有两个闭三维流形的一次同调都是三阶循环群，仅凭群本身看不出它们的定向几何有什么区别。把一个三阶类约去三，所得到的上链通常不能在整数中闭合，却可以在模整数的意义下闭合；与另一个整数类相乘后，还有可能测到三分之一。本章构造这项不随上链代表变化的配对，证明它能识别每个不为零的挠元，再把三维边界上的计算化成四维内部一张整数矩阵的逆。最后将方向反转，检查哪个符号真的改变了。

## 24.1　为什么取值在 $\mathbb Q/\mathbb Z$

设 $X$ 是连通、闭且定向的有限组合 $n$ 流形，$[X]$ 为整数基本类。记 $\operatorname{Tor}H^p(X;\mathbb Z)$ 为整数上同调中的挠子群，令 $p+q=n+1$，其中 $1\le p,q\le n$。系数列
$$
0\longrightarrow\mathbb Z\longrightarrow\mathbb Q
 \longrightarrow\mathbb Q/\mathbb Z\longrightarrow 0
$$
逐次给出奇异上链的短正合列：每条奇异单形上的值可以分别向上提升到有理数。其连接同态记为 $\beta:H^{p-1}(X;\mathbb Q/\mathbb Z)\to H^p(X;\mathbb Z)$。在有限胞腔上链中张量 $\mathbb Q$ 与取上同调可交换，因为整群的有理化保持短正合；具体地，有限个坐标中的分母可以同时清除。因此整数上同调映到有理上同调的核恰是挠子群。长正合列说明 $\beta$ 正好满射到这一群。

对 $a\in\operatorname{Tor}H^p(X;\mathbb Z)$、$b\in\operatorname{Tor}H^q(X;\mathbb Z)$，选 $\widetilde a$ 使 $\beta\widetilde a=a$，定义
$$
\lambda_X(a,b)=\langle\widetilde a\smile b,[X]\rangle\in\mathbb Q/\mathbb Z .
\tag{24.1}
$$
只用到了系数乘法 $\mathbb Q/\mathbb Z\times\mathbb Z\to\mathbb Q/\mathbb Z$；没有给 $\mathbb Q/\mathbb Z$ 假设一个环乘法。显式地，若整数上闭链 $A,B$ 代表 $a,b$，$z_X$ 是表示 $[X]$ 的整数循环，并且有 $\delta U=mA$（$m>0$，$U$ 为整数上链），则 $U/m$ 模掉整数是上闭链且连接像为 $a$。此时
$$
\lambda_X(a,b)=\frac{\langle U\smile B,z_X\rangle}{m}\pmod{\mathbb Z}.
\tag{24.2}
$$
式中可用任意这样的 $z_X$；$\delta((U/m)\smile B)=A\smile B$ 是整数上链，换循环只会改变一个整数。

换一个 $\beta$ 原像，两者之差来自 $H^{p-1}(X;\mathbb Q)$。这一差与 $b$ 的乘积是先乘 $b$ 的有理像再约化模整数，而 $b$ 的有理像为零。因此 (24.1) 不依赖原像，且自然是双线性的。若 $a,b$ 的阶分别为 $m_a,m_b$，则两者都杀掉 $\lambda_X(a,b)$，所以它的阶整除 $\gcd(m_a,m_b)$。特别地，互素阶的两项不可能配出非零值。

## 24.2　没有任何非零挠类能躲过这项测量

**定理 24.1（挠链接配对）。** (24.1) 是有限群的完美配对，即把左侧识别为右侧到 $\mathbb Q/\mathbb Z$ 的同态群，反之也成立；其交换符号为
$$
\lambda_X(a,b)=(-1)^{pq}\lambda_X(b,a).
\tag{24.3}
$$

**证明。** 先证完美性。对 $E=\mathbb Q$ 或 $\mathbb Q/\mathbb Z$，上链求值给出
$$
H^{p-1}(X;E)\ \cong\ \operatorname{Hom}_{\mathbb Z}(H_{p-1}(X;\mathbb Z),E).
$$
可从第八章的泛系数式得到，也可在有限胞腔链上直接看出。一个定义在循环群上的同态若杀掉边界，便是 $H_{p-1}$ 上的同态。它可延拓到全链群，因为链群模循环群是一个自由边界群，故循环群为直和因子；延拓自动为上闭链。若一个上闭链在循环上为零，它因子化到下一低次链群的边界子群。从自由有限秩群的子群把同态延拓到全群，在 Smith 基中只须解各个 $d\,y=x$；两个 $E$ 都可除，故该上闭链是一个上边界。比较映射不依赖选择，因为它始终是由循环求值给出的。

写 $T=\operatorname{Tor}H_{p-1}(X;\mathbb Z)$。在上式的求值模型中，$H^{p-1}(X;\mathbb Q)$ 的像正是那些在 $T$ 上为零的 $\mathbb Q/\mathbb Z$ 字符：一方向由有理数无挠立刻得到，另一方向在自由商的每个基元上选择一个有理提升。任一 $T$ 上的字符都可延拓到 $H_{p-1}$，因为后者是 $T$ 与某个自由群的直和。因此 $\beta$ 给出 $\operatorname{Tor}H^p(X;\mathbb Z)$ 与 $\operatorname{Hom}(T,\mathbb Q/\mathbb Z)$ 的识别。

由第九章的整数帽积对偶，$b\frown[X]$ 遍历 $T$。第八章的分次交换证明来自整数链对角的交换同伦，因此也允许先交换这两种系数的张量因子，再分别用整数相乘：
$$
\langle\widetilde a\smile b,[X]\rangle
=(-1)^{(p-1)q}\langle\widetilde a,b\frown[X]\rangle .
$$
差一个固定符号不影响上述同态群的识别，故左侧完美。有限阿贝尔群的每个 $\mathbb Z/d$ 因子都有 $d$ 个字符，并且非零元素能被一个字符测出；由直和分解同样得到右侧完美。

**对称性的证明。** 取有理上链 $U_0,V_0$ 满足 $\delta U_0=A,\delta V_0=B$（例如分别除以一个消灭其整类的正整数）。对基本循环求值，Leibniz 公式给
$$
0=\langle\delta(U_0\smile V_0),[X]\rangle
=\langle A\smile V_0,[X]\rangle
 +(-1)^{p-1}\langle U_0\smile B,[X]\rangle.
$$
约化模整数后，$V_0$ 成为上闭链，得以把 $A$ 和 $V_0$ 按次数 $p$、$q-1$ 交换。于是总符号是 $(-1)^p(-1)^{p(q-1)}=(-1)^{pq}$。注意不能在有理上链等式中直接交换两个未闭的上链；先约化，再用上同调的交换性，才得到 (24.3)。

## 24.3　边界上的小数，来自内部整数交叉矩阵

下面取 $W$ 为紧定向四维流形，$X=\partial W$ 连通，取外法向在前的边界定向，设给定有限组合三角剖分。假设 $H^2(W,X;\mathbb Z)$ 及 $H^2(W;\mathbb Z)$ 自由同秩，有一对互为求值对偶的基 $t_1,\ldots,t_d$ 与 $h_1,\ldots,h_d$；也就是 $\langle t_i\smile h_j,[W,X]\rangle=\delta_{ij}$。设 $H^3(W,X;\mathbb Z)=0$，且 $j:H^2(W,X;\mathbb Z)\to H^2(W;\mathbb Z)$ 在这些基下的矩阵 $Q$ 有非零行列式，即 $j(t_i)=\sum_j Q_{ji}h_j$。这里行索引取绝对上同调坐标，列索引取相对来源；借助配对，$Q_{ji}$ 也是 $\langle t_j\smile j(t_i),[W,X]\rangle$。两个二次类的交换不变号，故 $Q$ 对称。

**命题 24.2（负逆矩阵公式）。** 限制到边界把 $H^2(X;\mathbb Z)$ 识别为 $\mathbb Z^d/Q\mathbb Z^d$。若 $u,v$ 为绝对上同调基下的两个整数列向量，则
$$
\lambda_X(\overline u,\overline v)=-u^{\mathsf T}Q^{-1}v\pmod{\mathbb Z}.
\tag{24.4}
$$

**证明。** 先用对的上同调长正合列和 $H^3(W,X;\mathbb Z)=0$，得到上述商群；矩阵有非零行列式，所以此群全为挠群。取绝对整数上闭链 $A,B$ 代表 $u,v$，相对整数上闭链 $T_i$ 代表 $t_i$，并把它们看成在边界上为零的绝对上链。令 $c=Q^{-1}u$。有理上闭链 $A-\sum_i c_i T_i$ 的类为零，故有有理一上链 $V$ 满足
$$
\delta V=A-\sum_i c_i T_i .
$$
限制到 $X$ 后只剩 $\delta(V|_X)=A|_X$，所以 $V|_X$ 模整数是 $\overline u$ 的所需 Bockstein 原像。

取整数相对基本链 $z$，其边界是代表 $[X]$ 的循环（这也可直接把 $W$ 的有向顶单纯形相加，内部面抵消）。因此
$$
\begin{aligned}
\langle V|_X\smile B|_X,\partial z\rangle
 &=\langle\delta(V\smile B),z\rangle\\
 &=\langle A\smile B,z\rangle
   -\sum_i c_i\langle T_i\smile B,z\rangle .
\end{aligned}
$$
第一项为整数，第二项中的每个求值正是 $v_i$。模去整数后得到 $-c^{\mathsf T}v$，即 (24.4)。负号由上链先从绝对类减去相对类、再把边界求值改回内部求值得来。换 $u$ 或 $v$ 为另一个整数代表只改整数，因为乘 $Q\mathbb Z^d$ 后逆矩阵消掉 $Q$。

## 24.4　一个可算完的三维族

取 $W=D(E)$ 为 $S^2$ 上定向实二平面丛 $E$ 的单位圆盘丛，$X=S(E)$，底面和圆盘纤维的方向给出 $W$ 的方向。这里用 [Hatcher《Vector Bundles and K-Theory》§3.2 的整数 Thom 同构和 Euler 类定义](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf#page=91)：若 $t$ 是在每个定向纤维盘上取值 $1$ 的 Thom 类，忘掉相对条件后，它相当于底面 Euler 类的拉回。定义 $e$ 为 Euler 类在 $[S^2]$ 上的求值。若 $h$ 是底面二次生成元的拉回，则 $j(t)=eh$，且 $H^3(W,X;\mathbb Z)\cong H^1(S^2;\mathbb Z)=0$。配对 $\langle t\smile h,[W,X]\rangle=1$：可将底面生成元选成来自一点局部定向的类，再在一个平凡化圆盘内求值，底面和纤维两份局部生成元的积正好给总空间的局部定向。

当 $e\ne0$，用 $Q=(e)$ 即得 $H^2(X;\mathbb Z)=\mathbb Z/|e|$，且其自然生成元的自配对是 $-1/e$ 模整数。取 $e=3$ 时该值为 $2/3$；反转同一个边界的方向，则变成 $1/3$。循环群的生成元只能变为其本身或负元，而自配对对这次变换不变。因此这对定向数据不同，不是更换生成元造成的差异。若 $e=0$，商群变成 $\mathbb Z$，挠配对没有非零输入；此时也不该试图计算 $1/e$。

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
