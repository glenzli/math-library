# 第四十八章　一群自由下落的钟，什么时候会在有限固有时内聚在一起

第 18 章讨论了一束光的横向截面积如何被曲率改变。现在把光束换成一群携带钟的自由下落观测者，每条世界线都用自己的固有时参数化。如果这些观测者起初就在彼此接近，是否可以仅凭某种曲率条件推得它们必然在有限固有时内聚焦？答案由类时测地线束的体积变化控制，但其中必须区别三种不同的形变：整体膨胀、剪切及转动。

## 48.1　沿参考测地线选择三个可测量的空间方向

沿用第 18 章的 Lorentz 号型 $(-,+,+,+)$，单位制 $c=1$，曲率约定
$$
 \mathsf R(X,Y)Z=\nabla_X\nabla_YZ-\nabla_Y\nabla_X Z-
                           \nabla_{[X,Y]}Z .
$$
取一条未来指向的单位类时测地线 $\gamma(\tau)$，固有时为 $\tau$、切向量为 $U=d\gamma/d\tau$，满足 $\langle U,U\rangle=-1$、$\nabla_U U=0$。在其三维正交空间 $U^\perp$ 内，选择一组正交单位基 $E_1,E_2,E_3$ 并沿 $\gamma$ 平行移动，使空间位移的长度和体积可用普通 Euclidean 矩阵计算。

考虑围绕参考线的一族单位类时测地线，其变分场 $J_j$（$j=1,2,3$）满足 $[U,J_j]=0$，初始时 $\langle J_j,U\rangle=0$。由于
$$
 \frac d{d\tau}\langle J_j,U\rangle
 =\langle\nabla_U J_j,U\rangle=\langle\nabla_{J_j}U,U\rangle
 =\tfrac12 J_j\langle U,U\rangle=0 ,
$$
三条变分场始终垂直于参考世界线。定义 Jacobi 矩阵 $A_{ij}=\langle E_i,J_j\rangle$，其列表示三个相邻方向的位移。

**命题 48.1（类时 Jacobi 矩阵）。** 在上述条件下，
$$
 A''+\mathcal R A=0,\qquad
 \mathcal R_{ij}=\langle E_i,\mathsf R(E_j,U)U\rangle,
 \quad
 \mathcal R^{\mathsf T}=\mathcal R,\qquad
 \operatorname{tr}\mathcal R=\operatorname{Ric}(U,U).
 \tag{48.1}
$$

**证明。** 利用 Levi–Civita 联络无挠及 $[U,J_j]=0$，
$$
 \nabla_U\nabla_U J_j=\nabla_U\nabla_{J_j}U
   =\mathsf R(U,J_j)U=-\mathsf R(J_j,U)U,
$$
其中 $\nabla_U U=0$。在沿线平行的基底取分量便得矩阵方程。Riemann 曲率的指标交换对称性给 $\langle E_i,\mathsf R(E_j,U)U\rangle=\langle E_j,\mathsf R(E_i,U)U\rangle$。按照第 18 章的定义，Ricci 张量是 $X\mapsto\mathsf R(X,U)U$ 的迹；$U$ 方向被映到零，故迹只来自三个空间方向，即所给迹关系。证毕。

这相当于一个线性二阶变分方程。若某个时刻 $\det A=0$，就存在一个非零的初始组合标记，其对应的正交 Jacobi 位移在此刻消失。对于从初始三维截面正交出发的测地线族，这是到该截面的一个焦时刻。它反映束的局部体积压缩失败，不自动意味着参考测地线本身不能继续延伸。

## 48.2　由二阶偏差方程得到一阶膨胀方程

在 $A$ 可逆的区间定义形变矩阵 $B=A'A^{-1}$，并将其分解为
$$
 B=\tfrac13\theta I+S+\Omega,\qquad
 \theta=\operatorname{tr}B,\quad S=S^{\mathsf T},\ \operatorname{tr}S=0,\quad
 \Omega=-\Omega^{\mathsf T}.
 \tag{48.2}
$$
$\theta$ 是局部总体膨胀率，$S$ 描述去掉总体膨胀后的对称剪切，$\Omega$ 描述转动（涡量的反对称矩阵）。矩阵范数 $\|M\|_{\mathrm F}^2=\operatorname{tr}(M^{\mathsf T}M)$。

**定理 48.2（类时 Raychaudhuri 方程）。** 在束的 Jacobi 矩阵可逆的区间内，
$$
 B'=-\mathcal R-B^2,\qquad
 \theta'=-\tfrac13\theta^2-\|S\|_{\mathrm F}^2+\|\Omega\|_{\mathrm F}^2
                    -\operatorname{Ric}(U,U).
 \tag{48.3}
$$
若 $V(\tau)=|\det A(\tau)|$，则 $V'/V=\theta$。

**证明。** 对 $B$ 求导，使用 $(A^{-1})'=-A^{-1}A'A^{-1}$ 和 (48.1)，得到 $B'=A''A^{-1}-B^2=-\mathcal R-B^2$。取迹，利用 $S$ 无迹、$\Omega$ 反对称且对称矩阵与反对称矩阵的乘积迹为零，得
$$
 \operatorname{tr}(B^2)=\tfrac13\theta^2+\operatorname{tr}(S^2)
                      +\operatorname{tr}(\Omega^2)
 =\tfrac13\theta^2+\|S\|_{\mathrm F}^2-\|\Omega\|_{\mathrm F}^2 .
$$
结合 Ricci 迹关系即得 (48.3)。最后由可逆矩阵的行列式求导公式 $(\log|\det A|)'=\operatorname{tr}(A'A^{-1})$ 得 $V'/V=\theta$。证毕。

曲率进入的是 Ricci 张量沿测地线切向量的二次型。剪切的平方也会使膨胀率下降，而反对称转动项带相反符号。因此单独的 Ricci 曲率非负，还不能在任意带转动的束上直接给出同样聚焦估计。

**引理 48.3（无转动条件保持）。** 若某个初始时刻 $\Omega=0$，则只要 $A$ 在之后仍可逆，就始终有 $\Omega=0$。

**证明。** 由于 $\mathcal R$ 对称，取 (48.3) 第一式的反对称部分，记 $D=\theta I/3+S$，有 $\Omega'=-(D\Omega+\Omega D)$。这是沿已知连续矩阵 $D(\tau)$ 的齐次线性矩阵常微分方程。初始 $\Omega=0$ 的唯一解恒为零。证毕。

若测地线族在初始空间型超曲面上正交出发，初始形变矩阵确实对称：对切向量 $J_i,J_j$，因为无挠及切向量的 Lie 括号仍切于超曲面，$\langle J_i,\nabla_{J_j}U\rangle-\langle J_j,\nabla_{J_i}U\rangle=\langle U,[J_i,J_j]\rangle=0$。所以超曲面正交束是引理的一类自然应用。

## 48.3　有限固有时聚焦估计

**定理 48.4（无转动束的有限时聚焦界）。** 设参考单位类时测地线及曲率在 $[\tau_0,\tau_0+T]$ 上光滑延伸，起初 Jacobi 矩阵可逆且 $\Omega(\tau_0)=0$，并在这一段有 $\operatorname{Ric}(U,U)\ge0$。若 $\theta(\tau_0)=\theta_0<0$，且 $T\ge3/|\theta_0|$，则一定存在一个时刻
$$
 \tau_0<\tau_*\le \tau_0+\frac3{|\theta_0|}
 \quad\text{使得}\quad \det A(\tau_*)=0.
 \tag{48.4}
$$

**证明。** 反设在从 $\tau_0$ 到右端界限的整个区间内 $A$ 都可逆。由引理 48.3 和 (48.3) 得 $\theta'\le-\theta^2/3$，所以 $\theta$ 一直小于等于初始负值。因其不为零，求倒数导数得到
$$
 \left(\frac1\theta\right)'=-\frac{\theta'}{\theta^2}\ge\frac13 .
$$
积分后 $1/\theta(\tau)\ge1/\theta_0+(\tau-\tau_0)/3$。在 $\tau=\tau_0+3/|\theta_0|$ 处右边为零，但左边必须严格负；光滑曲率下 Jacobi 矩阵及其导数在有限段有有限值，若该处可逆，$\theta$ 也有限。因此假设矛盾，得结论。证毕。

这是一条条件明确的聚焦定理：如果参考世界线确实能光滑延伸至给出的时间界限，那么束的横向变分映射必须在某处奇异。本定理没有证明时空存在不能延拓的曲率奇点，也没有单凭局部聚焦推出某条测地线有限固有时终止。完整的时空奇点定理若要做这种结论，还需要适当的全局因果或初始截面假设；基础背景可参见 [Carroll 的广义相对论讲义](https://arxiv.org/abs/gr-qc/9712019)。

**例 48.5（平直时空中也能恰好达到聚焦界）。** 在 Minkowski 时空，取参考线为静止观测者。构造一族自由惯性世界线，空间初始标记为 $\mathbf a$，空间四速度为 $-c_0\mathbf a$（$c_0>0$），时间四速度取 $\sqrt{1+c_0^2|\mathbf a|^2}$。其固有时参数轨迹为
$$
 (t,\mathbf x)=\bigl(\tau\sqrt{1+c_0^2|\mathbf a|^2},
                     (1-c_0\tau)\mathbf a\bigr).
$$
在 $\mathbf a=0$ 的参考线取对 $\mathbf a$ 的偏导，就得 $A(\tau)=(1-c_0\tau)I$、$\theta(\tau)=-3c_0/(1-c_0\tau)$（$0\le\tau<1/c_0$）。曲率、剪切、转动都为零，聚焦恰在 $1/c_0=3/|\theta_0|$ 发生。所有惯性世界线却可以无困难继续通过这一事件。因此聚焦本身不能作为时空奇点的同义词。

## 习题

<div data-mb-exercise="ch48-ex01">

**48.1　体积半径的凹性。** 在 $A$ 可逆的无转动区间内令 $l=|\det A|^{1/3}$，用 (48.3) 推出 $l''/l$ 的公式。若 $\operatorname{Ric}(U,U)\ge0$，证明 $l$ 为凹函数；若 $l'(\tau_0)<0$，用切线不等式再得到有限时聚焦界。

</div>

<div data-mb-exercise="ch48-ex02">

**48.2　平直时空中的各向异性收窄。** 令 $\mathcal R=0,A(0)=I,A'(0)=-\operatorname{diag}(a_1,a_2,a_3)$，且 $a_i>0$。求第一个聚焦时刻、初始膨胀率，核对定理 48.4 的上界，并判断何时恰取等。

</div>

<div data-mb-exercise="ch48-ex03">

**48.3　有转动时的一个平直例子。** 在 $\mathcal R=0,A(0)=I$ 下取 $A'(0)=\Omega_0$，其中 $\Omega_0$ 在前两维为 $\left(\begin{smallmatrix}0&-a\\a&0\end{smallmatrix}\right)$，第三维为零，$a>0$。求 $A(\tau)$、体积及膨胀率，说明为什么该束并不聚焦。

</div>

<div data-mb-exercise="ch48-ex04">

**48.4　常各向同性潮汐矩阵。** 设 $\mathcal R=\kappa^2 I$、$\kappa>0$，$A(0)=I,A'(0)=-a I$、$a>0$。求 $A$ 和第一个正聚焦时刻，并与 $1/a$ 的一般聚焦上界比较。

</div>

<div data-mb-exercise="ch48-ex05">

**48.5　局部聚焦不等于整体奇点。** 利用例 48.5 证明每条固定 $\mathbf a$ 的轨迹都是全实数固有时定义的单位类时测地线，而静止参考测地线在 $1/c_0$ 发生 Jacobi 聚焦。说明这里失效的究竟是哪一个映射。

</div>

[查看习题解答](SOLUTIONS.md#第四十八章)
