# 第二十六章　Lie 双代数的 Drinfeld 双与 Manin 三元组

第二十四章把乘法 Poisson 张量在单位元的一阶数据写成 Lie 双代数：原 Lie 代数有自己的括号，其对偶空间也获得一个括号，两者以余循环条件连接。这一章将两个括号放进一个更大的 Lie 代数，并用自然的非退化对称配对来固定混合括号。困难不只是把两个向量空间直和；只有当原括号和对偶括号真正满足兼容关系时，直和才是 Lie 代数。证明将混合 Jacobi 精确化为一个可计算的四线性形式。

## 26.1 对偶括号及两种余伴随作用

设 $\mathfrak g$ 是实有限维 Lie 代数，$\delta:\mathfrak g\to\bigwedge^2\mathfrak g$ 为线性映射。沿用第二十四章的约定，对偶括号由

$$
\langle[\alpha,\beta]_*,X\rangle
=\delta(X)(\alpha,\beta)
$$

定义，其中 $\langle\alpha,X\rangle=\alpha(X)$，外积按通常的反对称配对取值。暂设这一对偶括号已经满足 Jacobi，即 $\mathfrak g^*$ 也是 Lie 代数。$\delta$ 是否满足原 Lie 代数的一余循环条件，此时还未假设。

对 $X,Y\in\mathfrak g$、$\alpha,\beta\in\mathfrak g^*$，分别定义二者的余伴随作用：

$$
\begin{aligned}
(\operatorname{ad}_X^*\alpha)(Y)&=-\alpha([X,Y]),\\
\beta(\operatorname{ad}_\alpha^*X)&=-[\alpha,\beta]_*(X).
\end{aligned}
$$

这两个记号形式相似，但施加作用的 Lie 代数不同。前者以原 Lie 代数的向量作用于余向量，后者以对偶 Lie 代数的余向量作用于原向量。在自然二重对偶识别下，第二个定义正是对偶 Lie 代数自己的余伴随作用。

令向量空间 $\mathfrak d=\mathfrak g\oplus\mathfrak g^*$，在其上定义对称双线性形式

$$
B(X+\alpha,Y+\beta)=\beta(X)+\alpha(Y).
$$

它非退化：若某个 $X+\alpha$ 与全部 $Y+\beta$ 的配对为零，分别取 $Y=0$ 或 $\beta=0$ 就得到 $X=0$ 和 $\alpha=0$。两个直和分量都完全各向同性（分量内部配对恒为零），且维数均为 $\dim\mathfrak g$，是这个非退化空间中的极大各向同性子空间。这里的“各向同性”是对称双线性形式的意义，不是前面辛形式的反对称配对。

## 26.2 保持配对迫使混合括号

希望原 Lie 代数和对偶 Lie 代数分别作为 $\mathfrak d$ 的子代数，并要求 $B$ 是不变形式，即对任何三个元素

$$
B([u,v],w)=B(u,[v,w]).
$$

若只保留两个分量自己的括号，并不给混合括号加约束，这一条件一般无法成立。

**命题 26.1（混合括号的唯一形式）。** 保留两种已知括号且要求 $B$ 不变，则唯一可能的反对称混合括号是

$$
[X,\alpha]_{\mathfrak d}
=-\operatorname{ad}_\alpha^*X+\operatorname{ad}_X^*\alpha .
$$

用此式定义直和的全部括号后，$B$ 确为不变形式；此处不必预先假定 $\delta$ 的余循环条件。

**证明。** 若混合括号为 $Z+\gamma$，对 $Y\in\mathfrak g$，不变性与反对称性给

$$
\gamma(Y)=B([X,\alpha]_{\mathfrak d},Y)
=-B(\alpha,[X,Y])=-\alpha([X,Y]).
$$

故其对偶分量唯一为 $\operatorname{ad}_X^*\alpha$。对 $\beta\in\mathfrak g^*$，

$$
\beta(Z)=B([X,\alpha]_{\mathfrak d},\beta)
=B(X,[\alpha,\beta]_*)=[\alpha,\beta]_*(X).
$$

所以原分量唯一为 $-\operatorname{ad}_\alpha^*X$。

反过来，按得到的式子定义混合括号后，三线性函数 $T(u,v,w)=B([u,v]_{\mathfrak d},w)$ 对前两个变量反对称。三变量全取同一个分量时 $T=0$；取两个原变量一个对偶变量时，

$$
T(X,Y,\alpha)=\alpha([X,Y]),\qquad
T(X,\alpha,Y)=-\alpha([X,Y]),
$$

取一个原变量两个对偶变量时，

$$
T(\alpha,\beta,X)=[\alpha,\beta]_*(X),\qquad
T(\alpha,X,\beta)=-[\alpha,\beta]_*(X).
$$

这些值及前两变量的反对称性说明 $T$ 在全部变量上交替。循环移动三个变量的符号为正，于是 $T(u,v,w)=T(v,w,u)$，即 $B$ 不变。$\square$

因此 $\mathfrak d$ 上反对称括号的全部结构已经被两种原括号和配对固定，剩下唯一的实质检查就是 Jacobi。

## 26.3 一个交替四形式包含全部混合 Jacobi

定义反对称括号的 Jacobi 表达式

$$
J(u,v,w)=[[u,v],w]+[[v,w],u]+[[w,u],v].
$$

不变性给出

$$
\begin{aligned}
B(J(u,v,w),z)
={}&B([u,v],[w,z])
-B([u,w],[v,z])\\
&+B([u,z],[v,w]).
\end{aligned}
$$

交换任意两个邻接变量，右侧由括号反对称与 $B$ 对称整体取反，所以这一四线性函数是交替四形式。由于 $B$ 非退化，$J=0$ 等价于此四形式恒为零。

**定理 26.2（Drinfeld 双的 Jacobi 判据）。** 保持 $\mathfrak g$ 和 $\mathfrak g^*$ 均为 Lie 代数的假设。由命题26.1 得到的括号满足 Jacobi，当且仅当

$$
\delta([X,Y])=\operatorname{ad}_X\delta(Y)-
\operatorname{ad}_Y\delta(X)
$$

对任意 $X,Y\in\mathfrak g$ 成立。这里 $\operatorname{ad}_X$ 对外积按导子作用，即 $\operatorname{ad}_X(U\wedge V)=[X,U]\wedge V+U\wedge[X,V]$。

**证明。** 对四形式的四个变量，由直和分解和多线性，只需取每个变量分别来自原分量或对偶分量。当至少三个变量来自同一个分量，利用四形式交替性可将这三个放在前面，由该分量自身的 Jacobi 得为零。这已消去除两边各取两个变量以外的全部情形。

因此只需计算 $B(J(X,Y,\alpha),\beta)$。根据上述四形式及混合括号，

$$
\begin{aligned}
B(J(X,Y,\alpha),\beta)
={}&\delta([X,Y])(\alpha,\beta)
+B([Y,\alpha],[X,\beta])\\
&-B([X,\alpha],[Y,\beta]).
\end{aligned}
$$

先计算第一项混合乘积。由余伴随定义，

$$
\begin{aligned}
B([Y,\alpha],[X,\beta])
={}&\delta(Y)(\alpha,\operatorname{ad}_X^*\beta)
+\delta(X)(\beta,\operatorname{ad}_Y^*\alpha).
\end{aligned}
$$

另一混合乘积只需交换 $X,Y$ 得到。再注意对 $r\in\bigwedge^2\mathfrak g$，

$$
(\operatorname{ad}_Xr)(\alpha,\beta)
=-r(\operatorname{ad}_X^*\alpha,\beta)
-r(\alpha,\operatorname{ad}_X^*\beta).
$$

这一恒等式在 $r=U\wedge V$ 时由定义展开四项即得，一般情形由线性性得到。故合并所有混合项可得

$$
B(J(X,Y,\alpha),\beta)
=\bigl[\delta([X,Y])-\operatorname{ad}_X\delta(Y)
+\operatorname{ad}_Y\delta(X)\bigr](\alpha,\beta).
$$

若 $\delta$ 是余循环，右侧全部为零，前面已经处理其余四形式分量，故 $\mathfrak d$ 的 Jacobi 成立。反过来，如果 Jacobi 成立，右侧对任意 $\alpha,\beta$ 都为零；对偶外积的配对分离所有双向量，恰得到余循环式。$\square$

这正好是第二十四章中 Lie 双代数的另外一个条件，因此从任何 Lie 双代数出发都能得到一个具有不变非退化对称形式的 Lie 代数 $\mathfrak d$，称为它的 Drinfeld 双。

## 26.4 反向从 Manin 三元组恢复双代数

称三元组 $(\mathfrak d,\mathfrak g,\mathfrak l)$ 为 Manin 三元组，如果 $\mathfrak d$ 为带非退化不变对称双线性形式 $B$ 的 Lie 代数，$\mathfrak g,\mathfrak l$ 是互补的各向同性 Lie 子代数，即 $\mathfrak d=\mathfrak g\oplus\mathfrak l$，两个限制配对均为零。

由于 $\mathfrak d$ 分解且 $B$ 非退化，跨分量配对在每一侧都非退化：若一个元素与另一分量配对恒零，它又与自己所在分量配对恒零，故与全空间配对恒零，只能是零。这也使两分量维数相等。因此 $\mathfrak l$ 可以通过配对与 $\mathfrak g^*$ 线性识别：

$$
\alpha_a(X)=B(a,X),\qquad a\in\mathfrak l.
$$

在这个识别下，把 $\mathfrak l$ 的 Lie 括号搬到 $\mathfrak g^*$，再取其对偶线性映射得到 $\delta:\mathfrak g\to\bigwedge^2\mathfrak g$。它的对偶满足 Jacobi，因为原本就是 $\mathfrak l$ 的 Lie 括号。命题26.1 说明 $\mathfrak d$ 的混合括号一定是前面唯一的形式，定理26.2 再由其 Jacobi 推出 $\delta$ 的余循环条件。故得到 Lie 双代数。

反向恢复或正向构造都由跨分量的配对唯一决定，互为逆过程。这给出 Lie 双代数与带着原分量、对偶分量的 Manin 三元组的代数对应；若再讨论 Lie 群积分，则仍需考虑第二十四章的连通性及周期障碍。

## 26.5 二维仿射代数的双括号

取 $[H,E]=E$，对偶基记 $h,e$，设 $\delta(H)=a H\wedge E$，$\delta(E)=b H\wedge E$。这是第二十四章中的二维双代数族。对偶括号为 $[h,e]_*=a h+b e$。由两种余伴随计算，

$$
\begin{aligned}
[H,h]&=a E,& [H,e]&=-a H-e,\\
[E,h]&=b E,& [E,e]&=-b H+h.
\end{aligned}
$$

例如 $[H,e]$ 的对偶分量为 $-e$，因为对 $E$ 取值是 $-e([H,E])=-1$；其原分量为 $-aH$，因为和 $h$ 的配对为 $[e,h]_*(H)=-a$，和 $e$ 的配对为零。其余各项按同一方式由两种分量分别读取。

当 $a=b=0$ 时，对偶代数变成阿贝尔代数，此时双括号就是原 Lie 代数与其余伴随表示的半直积

$$
[X+\alpha,Y+\beta]=[X,Y]+\operatorname{ad}_X^*\beta
-\operatorname{ad}_Y^*\alpha .
$$

这类具有自然对称配对的余切 Lie 代数将成为下一章构造三角 $r$ 矩阵图子代数的起点。

## 习题

<div data-mb-exercise="ch26-ex01">

设 $\delta=0$ 对任意有限维 Lie 代数 $\mathfrak g$。写出双括号及自然配对，说明对偶分量是阿贝尔理想，且两直和分量互补各向同性。

</div>

<div data-mb-exercise="ch26-ex02">

对正文中的二维仿射 Lie 双代数取 $a=1,b=0$。写出全部四个混合括号，并直接核验 $J(H,E,e)=0$。

</div>

<div data-mb-exercise="ch26-ex03">

原 Lie 代数取三维 Heisenberg 代数 $[X,Y]=Z$，$Z$ 为中心，设 $\delta(X)=\delta(Y)=0$、$\delta(Z)=X\wedge Y$。证明对偶括号满足 Jacobi，却不满足余循环条件；算出一个非零的混合 Jacobi 配对。

</div>

<div data-mb-exercise="ch26-ex04">

若原 Lie 代数 $\mathfrak g$ 是阿贝尔的，任意在 $\mathfrak g^*$ 上的 Lie 括号是否都定义 Lie 双代数？写出此时的混合括号，并确定哪个直和分量是阿贝尔理想。

</div>

<div data-mb-exercise="ch26-ex05">

设 $A:\mathfrak g\to\mathfrak h$ 是 Lie 双代数同构，即保持原括号且 $(A\wedge A)\delta_\mathfrak g=\delta_\mathfrak h A$。证明 $X+\alpha\mapsto AX+(A^{-1})^*\alpha$ 是两个 Drinfeld 双之间保持自然配对的 Lie 代数同构。

</div>

[查看习题解答](SOLUTIONS.md#第二十六章)
