# 第四十五章　引力波过去以后，落体为什么还在继续靠近

一段引力波若只在有限的仿射时间出现，开始和结束两边的时空都可以是平直的。假如两个探针在入波前横向速度相同，波一过便没有潮汐力，是否就意味着它们之后也会以同样的速度飞行？不能这样推：力消失只说它们此后各自匀速，经过波区时已被改过的相对速度并不会自动清零。本章用一个辛矩阵记下波区的全部横向传递，再看最容易漏掉的一种情形：当潮汐剖面的一次积分为零，所有一阶速度变化都抵消了，二阶仍然可以给出确定符号的速度记忆。

## 45.1　两边都平直，过渡仍取决于整段波

沿用 (44.1) 的 Brinkmann 坐标与同一条参考测地线的平行横向基。假设 $H$ 实对称、无迹，且在 $u\notin[0,T]$ 为零，这称为有限段的夹层平面波。设 $p=x'$，横向相空间演化为
$$
 \frac{d}{du}\begin{pmatrix}x\\p\end{pmatrix}
 =L(u)\begin{pmatrix}x\\p\end{pmatrix},\qquad
 L(u)=\begin{pmatrix}0&I\\H(u)&0\end{pmatrix}.
$$
令 $M(u)$ 从 $u=0$ 传到 $u$，$M(0)=I_4$。对 $J=\begin{pmatrix}0&I\\-I&0\end{pmatrix}$，有 $L^TJ+JL=0$，因此微分 $M^TJM$ 得
$$
 M(u)^TJM(u)=J,\qquad
 M(T)=\begin{pmatrix}A&B\\C&D\end{pmatrix}.
 \tag{45.1}
$$
这和第 44 章中的矩阵 $B=E'E^{-1}$ 是不同对象：本章的 $B$ 只指传递矩阵的右上角。辛性等价于任意两解 $x_1,x_2$ 的双线性量 $x_1^T x_2'-x_1'^T x_2$ 在传播中保持不变。

若一簇落体入波时 $x(0)=x_0,\ p(0)=0$，则
$$
 x(T)=A x_0,\quad p(T)=C x_0,\quad
 x(u)=[A+(u-T)C]x_0,\quad p(u)=C x_0\quad(u\ge T).
 \tag{45.2}
$$
因此 $C$ 就是横向速度记忆的线性映射，用前章起初平行的 $E$ 表示即 $C=E'(T)$、$A=E(T)$。它在两个平直区用同一参考测地线的平行标架比较；在该基上通常并非零。如果 $C x_0\ne0$，就没有一个与后续观察时刻无关的初末位移。这里只讨论精确平面波和指定的局部落体观测，不把这种结果当作一般渐近平直辐射系统在无穷远的记忆公式。

一个可算的例子是取波段内 $H=\omega^2\operatorname{diag}(1,-1)$。把在两端骤停的方形剖面理解为线性横向方程的理想极限，平滑逼近的基本解随剖面的 $L^1$ 误差连续。由两个标量方程得
$$
 A=\operatorname{diag}(\cosh\omega T,\cos\omega T),\qquad
 C=\operatorname{diag}(\omega\sinh\omega T,-\omega\sin\omega T).
 \tag{45.3}
$$
例如 $0<\omega T<\pi/2$，波内第二方向尚未聚到零；但在平直后区，起初平行的束仍在
$u=T+\cot(\omega T)/\omega$ 沿这个方向聚到零。会聚延迟到了曲率已经为零的区域，并不矛盾。

## 45.2　一次潮汐抵消了，二次速度变化仍然留下

**定理 45.1（零平均弱波仍有二阶速度记忆）。** 令 $H(u)=\varepsilon K(u)$，其中 $K$ 为光滑紧支撑于 $(0,T)$ 的实对称无迹 $2\times2$ 矩阵，且 $\int_0^T K(u)\,du=0$。记其原函数
$$
 Q(u)=\int_0^u K(s)\,ds
      =\begin{pmatrix} q_+(u)&q_\times(u)\\q_\times(u)&-q_+(u)\end{pmatrix}.
$$
对固定 $K,T$ 和小实参数 $\varepsilon$，
$$
 C=-\varepsilon^2 c_2 I+O(\varepsilon^3),\qquad
 c_2=\int_0^T\big(q_+^2+q_\times^2\big)\,du .
 \tag{45.4}
$$
若 $K$ 不恒为零，则 $c_2>0$。即使极化方向转动，这一首个非零速度记忆也指向束心。

**证明。** 初始 $E(0)=I,E'(0)=0$，故
$$
 E(u)=I+\varepsilon\int_0^u(u-s)K(s)E(s)\,ds .
$$
该 Volterra 算子在连续矩阵的上确界范数下有界；小 $\varepsilon$ 时迭代一次得 $E(u)=I+\varepsilon R(u)+O(\varepsilon^2)$，其中 $R(u)=\int_0^u(u-s)K(s)\,ds$，余项对 $[0,T]$ 一致。再微分积分式并在 $T$ 取值，
$$
 C=\varepsilon\int_0^T K(u)\,du
    +\varepsilon^2\int_0^T K(u)R(u)\,du+O(\varepsilon^3).
$$
第一项按假设为零。注意保持矩阵因子的次序：$Q'=K,\ R'=Q$，因此
$$
 \int_0^T K R\,du=[Q R]_0^T-\int_0^T Q^2\,du
                 =-\int_0^T Q^2\,du .
$$
最后一式用 $Q(0)=Q(T)=0$，不要求 $K$ 在不同时刻交换。任意二维实对称无迹矩阵满足 $Q^2=(q_+^2+q_\times^2)I$，即得 (45.4)。若 $K$ 非零，$Q$ 在某一区间非零，故积分严格为正。$\square$

$A$ 的一阶项仍是 $\varepsilon R(T)=\varepsilon\int_0^T Q(u)\,du$，没有理由也为零。所以「一阶速度抵消」不等于「一阶位移抵消」；即使再加一个条件使 $R(T)=0$，(45.4) 仍使二阶速度改变。波剖面若不满足零平均，首阶速度通常直接由 $\varepsilon\int K$ 给出，此时就不能移用 (45.4) 的等向符号。

## 45.3　微弱的二阶速度积累为后区的有限会聚

取定理 45.1 的非零剖面。小的非零 $\varepsilon$ 下 $A=I+O(\varepsilon)$ 可逆，且由第 44 章的零 Wronskian 条件，$C A^{-1}$ 对称。波后横向束矩阵可写成
$$
 E(u)= [I+(u-T)C A^{-1}]\, A .
$$
于是后区焦点由 $1+(u-T)\lambda_j=0$ 给出，这里 $\lambda_j$ 是 $C A^{-1}$ 的两个实特征值。由 (45.4)，二者均为 $-c_2\varepsilon^2+O(\varepsilon^3)$，对充分小的非零参数都是负值。两个焦距（可在同一点重合）因而满足
$$
 u_j-T=\frac1{c_2\varepsilon^2}\big(1+O(|\varepsilon|)\big).
 \tag{45.5}
$$
虽然生成速度变化需要只在波区做有限长度的微扰展开，波后 (45.2) 是精确仿射传播；所以这里不需要把波区的近似生搬到长时间。相关的讨论可见 [Zhang 等（2018）关于极化夹层波的分析](https://doi.org/10.1088/1475-7516/2018/05/030)。二阶效应极弱时，会聚出现在非常远的仿射距离，那里 Rosen 标签依然会失效，但 Brinkmann 度规已是平直的。

## 习题

<div data-mb-exercise="ch45-ex01">

**45.1　哪几条矩阵恒等式保证横向信息没有丢失。** 从 (45.1) 推出 $A^TC=C^TA,\ B^TD=D^TB,\ A^TD-C^TB=I$。若 $A$ 可逆，证明 $C A^{-1}$ 对称，并说明全传递矩阵是否会因 $A$ 奇异而不可逆。

</div>

<div data-mb-exercise="ch45-ex02">

**45.2　做一个在平直后区才出现的焦点。** 对 (45.3) 取 $\omega T=\pi/4$，求两条坐标轴上单位入波分离所得到的出波速度，以及后区首次会聚的位置。哪一方向永远不聚到零？

</div>

<div data-mb-exercise="ch45-ex03">

**45.3　一阶速度为零，一阶位移可以不为零。** 取光滑紧支撑的实函数 $\chi$，令 $K(u)=\chi'(u)\operatorname{diag}(1,-1)$。求 $A-I$ 的一阶系数与 $C$ 的二阶系数，给出使前者也消失的条件。

</div>

<div data-mb-exercise="ch45-ex04">

**45.4　极化方向不必保持固定。** 取光滑紧支撑的 $a(u),b(u)$，
$Q=\begin{pmatrix}a&b\\b&-a\end{pmatrix}$ 并设 $K=Q'$。找出使 $K(u)$ 在不同时刻一般不交换的极化条件，却从 (45.4) 得到同一类等向二阶会聚。若 $a,b$ 不同时为零，二阶系数会否因两者相位差抵消？

</div>

<div data-mb-exercise="ch45-ex05">

**45.5　改变弱波幅度后，后区焦距增减多少。** 在 (45.4) 的条件下，证明一阶速度记忆抵消后，小非零 $\varepsilon$ 的两个焦距为 $\varepsilon^{-2}$ 量级，并说明将 $\varepsilon$ 取负如何影响这一首项。若去掉零平均假设，为什么不能断言仍有两个后区焦点？

</div>

[查看习题解答](SOLUTIONS.md#第四十五章)
