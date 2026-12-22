# 第十章　箭头复合时，辛形式怎样传到底空间

一条运动从 $y$ 到 $x$，另一条从 $z$ 到 $y$，把两条接起来就从 $z$ 到 $x$。在辛流形上，若给首端和末端记相反符号，接合处的两份记录便抵消。这个简单的差分例子提示我们：可以在「所有箭头」上放一个非退化辛形式，同时让「所有状态」上的 Poisson 括号退化。本章证明，只要辛形式随箭头复合有正确的加法，状态上的括号就已经由箭头唯一决定。

## 10.1 可复合的箭头只在一个子流形上

一个 **Lie 群胚** $\mathcal G\rightrightarrows M$ 由箭头流形 $\mathcal G$ 与对象流形 $M$ 构成。箭头 $g$ 从 $s(g)$ 指向 $t(g)$，源 $s$ 与靶 $t$ 都是满的浸没。$1_x=u(x)$ 是 $x$ 的单位箭头，$g^{-1}$ 交换源和靶。乘法定义在
$$
\mathcal G^{(2)}=\{(g,h):s(g)=t(h)\},\qquad m(g,h)=gh
$$
上，意思是先走 $h$，再走 $g$。它满足结合、单位和逆元法则，所有结构映射光滑。可复合对组成子流形，因为 $s,t$ 均为浸没；其切向量对 $(Y,Z)$ 满足 $D s(Y)=D t(Z)$。在后面每次用到乘法的微分时，都只有这样的切向量对可以代入。

在 $\mathcal G$ 上给辛形式 $\Omega$，若
$$
m^*\Omega=\operatorname{pr}_1^*\Omega+\operatorname{pr}_2^*\Omega
\quad\text{在 }\mathcal G^{(2)}\text{ 上},
\tag{10.1}
$$
称它为**乘法辛形式**，并称 $(\mathcal G,\Omega)$ 为辛群胚。与第二章一样，我们取 $\iota_{X_F}\Omega=-dF$，写 $\{F,H\}_{\mathcal G}=X_F(H)$。这是辛形式的 Poisson 括号：Cartan 公式使 $\mathcal L_{X_F}\Omega=0$，从而 $\iota_{[X_F,X_H]}\Omega=-d\{F,H\}_{\mathcal G}$，用这个括号恒等式作用在第三个函数上即得 Jacobi 恒等式。

**命题 10.1（单位、逆元与两个纤维）。** 在辛群胚中，单位截面 $u(M)$ 是 Lagrange 子流形，反演 $\mathrm{inv}(g)=g^{-1}$ 满足 $\mathrm{inv}^*\Omega=-\Omega$。对任意箭头 $g$，
$$
\dim\mathcal G=2\dim M,\qquad
\bigl(\ker D_gs\bigr)^{\perp_\Omega}=\ker D_gt.
\tag{10.2}
$$

**证明。** 在单位对 $(1_x,1_x)$ 处把式 (10.1) 沿 $x$ 拉回，左侧是 $u^*\Omega$、右侧是 $2u^*\Omega$，故 $u^*\Omega=0$。沿 $g\mapsto(g,g^{-1})$ 拉回，左侧为 $(u\circ t)^*\Omega=0$，右侧为 $\Omega+\mathrm{inv}^*\Omega$，得反演公式。

为比较两个纤维，在可复合对 $(g,1_{s(g)})$ 处取 $(Y,0)$、$(0,Z)$，其中 $Y\in\ker D_gs$、$Z\in\ker D_{1_{s(g)}}t$。两个都是可复合切向量。其乘法微分分别为 $Y$ 与 $D L_g(Z)$；这里 $L_g(h)=gh$ 将 $t^{-1}(s(g))$ 微分同胚地送到 $t^{-1}(t(g))$，逆是 $L_{g^{-1}}$。所以式 (10.1) 的右边对这两个切向量为零，左边说明 $\ker D_gt\subset(\ker D_gs)^{\perp_\Omega}$。若令 $D=\dim\mathcal G,\ n=\dim M$，两核均为 $D-n$ 维，而正交补为 $n$ 维，故 $D\le2n$。另一方面单位截面是 $n$ 维各向同性子流形，辛线性代数给 $n\le D/2$。因此取等号，两核严格互为辛正交，单位截面也正好为半维。

## 10.2 靶拉回使 Poisson 括号闭合

**定理 10.2（底空间的 Poisson 结构）。** 辛群胚的对象空间有唯一 Poisson 括号使 $t$ 为 Poisson 映射，即
$$
\{t^*f,t^*k\}_{\mathcal G}=t^*\{f,k\}_M .
\tag{10.3}
$$
源 $s$ 为反 Poisson 映射，且对任意 $f,k$ 有 $\{s^* f,t^* k\}_{\mathcal G}=0$。

**证明。** 由 $\iota_{X_{t^*f}}\Omega=-d(t^*f)$，$X_{t^*f}$ 与 $\ker Dt$ 正交；由式 (10.2) 知它切于源纤维。对可复合对 $(g,h)$，记 $R_h(g)=gh$ 为右平移。下面证明这个场沿右平移一致。乘法 $m$ 是浸没：用 $(g,h)\mapsto(gh,h)$ 将可复合对变成满足 $s(gh)=s(h)$ 的同源对，逆式为 $(k,h)\mapsto(kh^{-1},h)$；同源对的第一投影是浸没，因为指定第一分量的切向量后，可利用 $s$ 为浸没而配出同源的第二分量。

现在给定 $W\in T_{gh}\mathcal G$，取可复合 $(Y,Z)$ 使 $D m(Y,Z)=W$。另一个可复合切向量是 $(X_{t^*f}(g),0)$。式 (10.1) 给出
$$
\begin{aligned}
\Omega_{gh}\bigl(DR_h(X_{t^*f}(g)),W\bigr)
 &=\Omega_g\bigl(X_{t^*f}(g),Y\bigr)\\
 &=-df_{t(g)}(D_gt\,Y)=-d(t^*f)_{gh}(W).
\end{aligned}
$$
末式用 $t(gh)=t(g)$。由非退化性，右平移后的速度正是 $X_{t^*f}(gh)$。因此 $X_{t^*f}(t^*k)$ 在每条靶纤维上是常值：每个箭头 $g$ 都由 $1_{t(g)}$ 沿 $R_g$ 得到，而 $t$ 不随右平移改变。把这个函数限制到单位截面定义为 $\{f,k\}_M$，即得式 (10.3)。它光滑，且反对称、Leibniz 与 Jacobi 均可拉到 $\mathcal G$ 检查，由 $t$ 满而读回。显然此定义唯一。

由 $s=t\circ\mathrm{inv}$ 和反演反辛，$s$ 反 Poisson。又 $X_{t^*k}$ 切于源纤维，故它作用在 $s^*f$ 上为零，反对称性给出所求交叉括号。证明没有要求源纤维或靶纤维连通。

## 10.3 单位处的无穷小方向正是余切丛

在单位点定义 $A_x=\ker D_{1_x}s$，并令锚为 $D_{1_x}t:A_x\to T_xM$。任一 $A$ 的截面 $a$ 可延伸到源纤维方向：
$$
a^\rightarrow(g)=D R_g\bigl(a(t(g))\bigr).
$$
称为右不变延伸。两个这种场的 Lie 括号仍切于源纤维，且仍右不变，因为可以在每条源纤维上取括号，而右平移在对应纤维间是微分同胚。将此括号限制到单位处，定义 $A$ 的截面括号。系数 $f$ 的右不变延伸是按 $t^*f$ 相乘，故截面括号满足锚的 Leibniz 法则。

**命题 10.3（与余切 Lie 代数丛的一致性）。** 下式给出与第六章余切 Lie 代数丛的同构：
$$
I_x:A_x\longrightarrow T_x^*M,\qquad
I_x(a)(v)=-\Omega_{1_x}(a,D_xu(v)).
\tag{10.4}
$$

**证明。** 若 $I_x(a)=0$，$a$ 与整个 Lagrange 子空间 $D_xu(T_xM)$ 正交，故 $a$ 自己也在该子空间中。它还在 $\ker Ds$ 内，而 $s\circ u=\mathrm{id}$，所以 $a=0$。两侧秩都为 $\dim M$，故是光滑丛同构。对于任意局部函数 $f$，$X_{t^*f}$ 已在定理 10.2 的证明中说明为右不变，它的单位限制由式 (10.4) 映到 $df$。其锚由式 (10.3) 映到 $X_f$。两个这种右不变场的括号为 $X_{t^*\{f,k\}}$，所以在单位处对应 $d\{f,k\}$，正是第六章的 $[df,dk]_\pi$。任意局部一形式都可用坐标的全微分作标架，两种截面括号均有同一锚的 Leibniz 法则；因此在全微分上的计算已判定整个括号。

**例题 10.4（成对箭头）。** 用一个辛流形验证箭头形式的乘法性。

**解。** 设 $(M,\omega)$ 本身辛。取 $\mathcal G=M\times M$，$(x,y)$ 由 $y$ 指向 $x$，乘法为 $(x,y)(y,z)=(x,z)$。形式 $\operatorname{pr}_1^*\omega-\operatorname{pr}_2^*\omega$ 是辛的；乘法时中间变量 $y$ 的两项抵消，故满足式 (10.1)。定理 10.2 诱导出 $M$ 上原来的辛 Poisson 括号。

**例题 10.5（对象不动，不等于箭头没有方向）。** 求余切纤维加法群胚诱导的底括号。

**解。** 在 $T^*M$ 上取同纤维加法为乘法，$s=t$ 均等于丛投影。典范一形式 $\theta$ 的读数是协向量在投影速度上的值，在可复合对上投影到的是同一个速度，故 $m^*\theta=\operatorname{pr}_1^*\theta+\operatorname{pr}_2^*\theta$。因此 $-d\theta$ 是乘法辛形式。由一个映射同时 Poisson 和反 Poisson，且其满，所诱导的底空间括号必为零。这里每个对象的全部箭头仍可形成维数为 $\dim M$ 的加法群。

这给出了一类全局实现；一般 Poisson 流形是否存在这样的积分，不能由本章反推。可对照 Weinstein 的原文 [Symplectic groupoids and Poisson manifolds](https://doi.org/10.1090/S0273-0979-1987-15473-5) 与 Meinrenken 的 [Introduction to Poisson Geometry](https://www.math.utoronto.ca/mein/teaching/MAT1341_PoissonGeometry/Poisson8.pdf) 中辛群胚部分。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**练习 10.1。** 在 $\mathcal G\times\mathcal G\times\mathcal G$ 上用形式 $\Omega\oplus\Omega\oplus(-\Omega)$。证明辛群胚的乘法图是 Lagrange 子流形；反过来，若乘法图是 Lagrange 子流形，说明为何有式 (10.1)。

</div>

<div data-mb-exercise="ch10-ex02">

**练习 10.2。** 在例题 10.4 的成对箭头中，直接求 $t^*f$ 与 $s^*f$ 的 Hamilton 场，核对靶、源和交叉三个括号。再写出单位处的同构 $I$。

</div>

<div data-mb-exercise="ch10-ex03">

**练习 10.3。** 令对象空间为 $S^1$，将 $T^*S^1$ 的每条实协向纤维按 $p\sim p+1$ 取商。表明同纤维加法与辛形式 $dq\wedge dp$ 都下降，且底空间括号为零；说明典范一形式 $p\,dq$ 本身是否下降。

</div>

<div data-mb-exercise="ch10-ex04">

**练习 10.4。** 两个辛群胚的直积按坐标复合，并用两个辛形式的和。证明这是辛群胚，且底空间恰为两个 Poisson 结构的直和，特别是不同对象因子的函数交叉括号为零。

</div>

<div data-mb-exercise="ch10-ex05">

**练习 10.5。** 把原群胚的源、靶互换，箭头逆着读，乘法规定为原次序的反向，但保持相同的 $\Omega$。证明仍是辛群胚，计算诱导的底空间括号；若同时把 $\Omega$ 换成 $-\Omega$，结果又是什么？

</div>
