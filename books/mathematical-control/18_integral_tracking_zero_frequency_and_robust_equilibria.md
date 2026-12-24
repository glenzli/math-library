# 第十八章　积分跟踪的零频秩与鲁棒平衡

设恒定设定值已经给定，但有多少热量从房间漏掉并不知道。若只靠名义模型预先加一份输入，参数一变就容易留下稳态温差。让控制器累加温差则不同：只要温差一直不为零，控制器的积分状态就不能停在一个有限平衡上。这条思路的难点，是先要让包括积分状态在内的闭环确实稳定。本章把该可行性化为一个零频的矩阵秩判据，再解释为什么稳定以后，少量参数变动不会重新产生恒定误差。

## 18.1 一个稳定化判据怎样查出积分方向

称实对 $(A,B)$ 可稳定，若存在实增益 $K$ 使 $A+BK$ 为 Hurwitz。以下左特征向量用复行向量，以允许非实特征值。

**引理 18.1（稳定化的左特征向量检验）。** $(A,B)$ 可稳定当且仅当不存在满足
$$
qA=\lambda q,\qquad qB=0,\qquad q\ne0,\qquad \operatorname{Re}\lambda\ge0
\tag{18.1}
$$
的复行向量 $q$。

**证明。** 若有这种 $q$，则 $q(A+BK)=\lambda q$ 对任何增益成立，故不可稳定。反过来，取第三章的可达子空间 $\mathcal U=\operatorname{span}\{\operatorname{im}B,\operatorname{im}AB,\ldots,\operatorname{im}A^{n-1}B\}$。它对 $A$ 不变，按 $\mathcal U$ 及其补空间分块：
$$
A=\begin{pmatrix}A_u&A_{12}\\0&A_c\end{pmatrix},\qquad B=\begin{pmatrix}B_u\\0\end{pmatrix}.
$$
若补空间上的 $A_c$ 有实部非负的特征值，任一相应左特征向量补上前面的零块就给（18.1）；所以 $A_c$ 必 Hurwitz。$\mathcal U$ 上的 $(A_u,B_u)$ 可达，因为每个 $A^jB$ 的像都由对应的 $A_u^jB_u$ 在该部分给出，反过来这些像张成 $\mathcal U$。转置对 $(A_u^{\mathsf T},B_u^{\mathsf T})$ 因而可观测：各阶输出全零的向量垂直于可达像而只能为零。用[第七章的构造性观测器](07_luenberger_observers_and_detectability.md)对转置对取增益，再转回即可使 $A_u+B_uK_u$ Hurwitz。将增益在补空间上取零，全体闭环为两个 Hurwitz 块组成的块上三角矩阵，因而 Hurwitz。

取常量状态扰动 $d_x$、输出偏置 $d_y$、参考 $r$，考虑
$$
\dot x=Ax+Bu+d_x,\quad e=Cx+Du+d_y-r,\quad
\dot z=e,\quad u=K_x x+K_z z,
\tag{18.2}
$$
积分状态 $z$ 与输出误差同维。齐次的扩充系统在加反馈前的矩阵为
$$
A_a=\begin{pmatrix}A&0\\ C&0\end{pmatrix},\qquad B_a=\begin{pmatrix}B\\D\end{pmatrix}.
$$

**命题 18.2（积分扩充的零频判据）。** 若 $e\in\mathbb R^p$，则扩充对 $(A_a,B_a)$ 可稳定，恰当且仅当原对 $(A,B)$ 可稳定且
$$
\begin{pmatrix}A&B\\C&D\end{pmatrix}
\quad\text{的行秩为 }n+p .
\tag{18.3}
$$
这个矩阵只在零频加入了新的要求。

**证明。** 写扩充左特征向量为 $(q,\eta)$。满足（18.1）的扩充方程化为
$$
qA+\eta C=\lambda q,\qquad 0=\lambda\eta,\qquad qB+\eta D=0.
$$
对 $\lambda\ne0$，必须 $\eta=0$，恰得到原对在这个特征值上的障碍。对 $\lambda=0$，非零 $(q,\eta)$ 同时让左右两块归零，恰是（18.3）的行秩不足。若（18.3）满行秩，特别排除了 $\eta=0$ 的零频障碍；若原对不可稳定，任何实部非负的原障碍也可用 $\eta=0$ 嵌入到扩充系统。所以两条件合起来与扩充可稳定等价。

## 18.2 稳定之后，积分式直接锁定平衡输出

**命题 18.3（恒定负荷的零稳态误差）。** 一旦选定 $(K_x,K_z)$ 使（18.2）的齐次闭环为 Hurwitz，则对任意常量 $d_x,d_y,r$，有唯一平衡并且所有初值指数趋向它，且 $e(t)\to0$。若有限维模型参数作足够小的变化而保留积分式 $\dot z=e$，同一个增益仍有此结论。

**证明。** 将 $(x,z)$ 合为状态 $\xi$，闭环写成 $\dot\xi=M\xi+b$，其中 $b$ 为常向量。Hurwitz 的 $M$ 可逆，因此唯一平衡是 $-M^{-1}b$，离开平衡的状态按 $e^{Mt}$ 衰减。在平衡上积分状态的导数为零，而该导数就是实际输出误差，故 $e=0$。小扰动下可沿用[第四章的 Lyapunov 判据](04_linear_stability_and_lyapunov_equations.md)：选 $P>0$ 使 $M^{\mathsf T}P+PM=-I$，当 $\|\Delta M\|$ 充分小时，附加项 $\Delta M^{\mathsf T}P+P\Delta M$ 的范数小于一，仍证稳定。新的常量源改变平衡点，但 $\dot z=e$ 仍迫使其输出误差严格为零。

值得分别检查两条限制：误差测量的常量偏置也被积分器当成真实误差，故这里的零误差是（18.2）明确写出的 $e$；另一个限制是未对输入作饱和约束，因此此处不能推断有幅度限制时仍能达到任意远的设定值。

## 18.3 只从误差信号获知参考时，至少需要多少常值状态

假设 $A$ 可逆，暂把扰动置零，控制器只接收 $e$，不单独接收参考或状态。写任意线性控制器为
$$
\dot z=Fz+Ge,\qquad u=Hz+Je,\qquad e=Cx+Du-r .
$$

**命题 18.4（零频内模的维数下界）。** 若这个互联系统良定义，齐次闭环为 Hurwitz，并且对所有常量参考 $r\in\mathbb R^p$ 都有 $e(t)\to0$，则
$$
(D-CA^{-1}B)H(\ker F)=\mathbb R^p,
\qquad \dim\ker F\ge p .
\tag{18.4}
$$

**证明。** 所有轨迹趋向各自唯一的平衡，且该平衡误差为零。在那里，控制器状态满足 $Fz=0$，输入只剩 $u=Hz$。开环平衡还给 $x=-A^{-1}BHz$，所以参考必须属于 $(D-CA^{-1}B)H(\ker F)$。既然每个 $r$ 都可实现，这个像就必须填满整个输出空间，其源空间至少有 $p$ 维。$F$ 的这些零方向在没有误差推动时可以维持常量，正是常值信号发生器在控制器里的最简单形式。

（18.4）只是这个误差输入结构下的必要条件，不表示任意带 $p$ 个积分器的闭环都会稳定；稳定性仍要检查。允许控制器直接利用已知参考作准确前馈时，上一章已给出不带积分状态的标称调节，这不在本命题的假设中。思想来源参见 [Hautus 的左特征向量判据](https://research.tue.nl/en/publications/controllability-and-observability-conditions-of-linear-autonomous/)及 [Francis 与 Wonham 的内模原理](https://doi.org/10.1016/0005-1098(76)90006-6)；这里仅给常量参考的有限维论证。

## 习题

<div data-mb-exercise="ch18-ex01">

对 $\dot x=-a x+u+d,\ e=x-r$ 取 $\dot z=e,\ u=-x-2z$。用 $a=2,d=1,r=3$ 求闭环特征根与平衡；把 $a$ 改成三，核对同一控制律仍无稳态误差。

</div>

<div data-mb-exercise="ch18-ex02">

把标量积分改成有泄漏的 $\dot z=x-r-\varepsilon z$，其中 $\varepsilon>0$，其余方程为 $\dot x=-\alpha x-\beta z+d$，$\alpha,\beta>0$。证明闭环稳定，求稳态误差，并分别解释 $\varepsilon>0$ 和 $\varepsilon\to0$ 的结果。

</div>

<div data-mb-exercise="ch18-ex03">

仍取上一章的 $\dot x=-x+u,\ e=x-u-r$，此处加 $\dot z=e$。直接找出齐次扩充对一个无法移动的零特征值，并求 $r\ne0$ 时 $x+z$ 的演化。

</div>

<div data-mb-exercise="ch18-ex04">

若 $A$ 可逆、系统只有一个标量输入但有两个受控输出，证明仅靠误差接入的线性控制器，不论含多少状态，都不能稳定跟踪任意二维常量参考。再用（18.3）比较全状态积分扩充的障碍。

</div>

<div data-mb-exercise="ch18-ex05">

取 $\dot x=-x+u,\ e=x-r$。若控制器只读误差，使用 $\dot z=-a_c z+e,\ u=-b_c z-k_c e$，其中 $a_c>0$，假设齐次闭环稳定。求一般常量 $r$ 的稳态误差；然后举一个无积分但直接读取 $r$ 的稳定零误差控制律。

</div>
