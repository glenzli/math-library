# 第二十二章　绕过三种偏振后，干涉条纹为何移位

同一束完全偏振的光，每换一种分析方向就衰减一点。只记三次透过率，似乎无论按顺时针还是逆时针绕回原偏振，最后都应该相同。对于强度的确如此；让返回的光与参考臂相干叠加，条纹却可能向相反的方向移动。要分清两种实验，先把互相叠加的三个振幅相乘，再问乘积的复相角究竟取决于怎样的偏振球三角形。

## 22.1　单个 Jones 相位任意，三边相位和却固定

取单位 Jones 列 $a,b,c$，各代表一个纯偏振方向。记它们在偏振球上的单位向量依次为 $u,v,w$，并按[第二十一章](21_lossless_jones_rotations_and_composed_waveplates.md)固定空间取向及 $L=(L_1,L_2,L_3)$ 的乘法约定。设
$$
 B(a,b,c)=(a^\dagger b)(b^\dagger c)(c^\dagger a).
\tag{22.1}
$$
各列单独乘任意单位复数时，三因子的相位变动首尾抵消，因此 $B$ 只依赖三个偏振方向及它们的顺序。若任一对反极，即对应 Jones 列正交，则 $B=0$，没有可读相角。否则记 $\Gamma=\arg B$，相角以模 $2\pi$ 理解。

**定理 22.1（三点积的精确计算）。** 对任意三个单位偏振球点，
$$
 B=\frac{1+u\cdot v+v\cdot w+w\cdot u+i\,u\cdot(v\times w)}4,
 \qquad
 |B|^2=\frac{(1+u\cdot v)(1+v\cdot w)(1+w\cdot u)}8.
\tag{22.2}
$$
因此在 $B\ne0$ 时，顺序反转使 $\Gamma$ 变号；三对透过率只能决定模，不能决定反转前后的哪一个相角。

**证明。** 令 $P_a=aa^\dagger=(I+u\cdot L)/2$，对 $b,c$ 类推。展开秩一矩阵乘积，得到 $\operatorname{tr}(P_a P_b P_c)=B$。迹展开的一次项全零；二次项由 $\operatorname{tr}(L_jL_k)=2\delta_{jk}$ 给出三个点积；三次项由式 (21.1) 给出 $2i(u\times v)\cdot w$。加上 $\operatorname{tr}I=2$，除以 $8$ 就是式 (22.2) 左式。再用 $|a^\dagger b|^2=\operatorname{tr}(P_aP_b)=(1+u\cdot v)/2$ 即得右式。反序使有向标量三重积变号，但三个点积不变。反转前后的相角在 $\Gamma=0,\pi$ 时本来就等同，其余情况下相反而不同。

**例 22.2（直接算一个球面八分体）。** 令 $a=(1,0)^{\mathsf T}$、$b=(1,1)^{\mathsf T}/\sqrt2$、$c=(1,i)^{\mathsf T}/\sqrt2$。对应向量依次为 $e_1,e_2,e_3$。它们的三对透过率都是 $1/2$，而 $B=(1+i)/4$，相角是 $\pi/4$。把后两个状态交换，振幅的模仍相同，相角变为 $-\pi/4$。

## 22.2　相角是所围有向球面面积的一半

这里的边是两个偏振状态之间的**短大圆弧**，不是必须真的移动光路，也不是绕着实验台取路径。先限于 $u,v,w$ 在同一个开半球内，令 $T$ 是在其中由三个短弧围出的有向小三角形，边按 $u\to v\to w\to u$。边退化时取面积为零。

**定理 22.3（短弧三角形的几何相位）。** 设三个球点在一个开半球内，记 $\Omega(T)$ 为按球面外法向选定的有向面积。则
$$
             \Gamma \equiv \frac12\Omega(T)\pmod{2\pi}.
\tag{22.3}
$$
这个符号对应式 (22.1) 的乘积次序；若改用它的共轭，相角符号也要一起改。

**证明。** 可用[前章的无损转动](21_lossless_jones_rotations_and_composed_waveplates.md)将所用开半球的中心送到 $e_1$。共同酉矩阵保持内积，定向转动保持有向面积。对 $s=(\cos\theta,\sin\theta\cos\phi,\sin\theta\sin\phi)$，选 Jones 代表
$$
 A(s)=\big(\cos(\theta/2),e^{i\phi}\sin(\theta/2)\big)^{\mathsf T}.
$$
波的公共相位选为令第一分量实且为正。在开半球内它无零点；在 $\theta=0$ 处，第二分量也可写作 $(s_2+i s_3)/\sqrt{2(1+s_1)}$，从而这个代表光滑，虽极角 $\phi$ 本身无定义。定义实一形式 $\omega=-i A^\dagger dA$。直接求导可得
$$
 \omega=\sin^2(\theta/2)\,d\phi,\qquad
 d\omega=\tfrac12\sin\theta\,d\theta\wedge d\phi.
\tag{22.4}
$$
第二式是球面的半个有向面积元，在极点按光滑形式延拓。

再比较一条短弧上的积分与边两端的相对相角。以两端 $A(s_0),A(s_1)$ 作为起始代表。将末端代表乘适当相位成为 $q$，使 $A(s_0)^\dagger q=\cos\alpha$ 正实，其中 $\alpha\in[0,\pi/2)$。若 $\alpha>0$，可令 $b_0=(q-\cos\alpha\,A(s_0))/\sin\alpha$。于是
$$
 P(t)=\cos t\,A(s_0)+\sin t\,b_0,\qquad 0\le t\le\alpha.
$$
它满足 $P^\dagger P'=0$。在 Jones 正交基 $(A(s_0),b_0)$ 中，偏振球轨迹为 $(\cos2t,\sin2t,0)$，所以走的正是短弧；换回原基只做前章的一个定向转动。若两端重合，短弧与该相角都为零。

沿短弧写 $P=e^{i\eta}A$，可取连续的 $\eta$ 且 $\eta(0)=0$。条件 $P^\dagger dP=0$ 变为 $d\eta=-\omega$。末端为了让与起点内积为正实而乘的相位，正是 $-\arg(A(s_0)^\dagger A(s_1))$。于是每条短弧上的 $\int\omega$ 等于边相角（模 $2\pi$）。三条相加即为 $\Gamma$，再用 Stokes 定理及 (22.4) 得 $\Gamma\equiv\int_{\partial T}\omega=\int_Td\omega=\Omega(T)/2$。若不满足共同开半球的限制，式 (22.2) 仍可用于非零乘积，但不能未经取向与面积分支的讨论直接套用这里的小三角形。

## 22.3　实际偏振片的顺序怎样写进振幅

若准备状态是 $a$，沿同一臂依次做理想投影 $P_b,P_c,P_a$，则最终场为
$$
 P_aP_cP_b a=(a^\dagger c)(c^\dagger b)(b^\dagger a)\,a=\overline B\,a.
$$
因此该次序最终的强度是 $|B|^2$，相对初始振幅的相位是 $-\Gamma$。交换中间两片回到 $B a$。若只测最后亮度，二者确实不可区分；若与已知相位的同偏振参考振幅 $r e^{i\varphi}$ 叠加，强度含 $2r|B|\cos(\arg(\overline B)-\varphi)$，才显现相位差。这里理想化掉了两臂额外传播相位；不作参考或校准，不能把条纹位移全归给偏振三角形。

## 习题

[查看本章题解](SOLUTIONS.md#第二十二章)

<div data-mb-exercise="ch22-ex01">

**练习 22.1（带方向的八分体）。** 对 $a=(1,0)^{\mathsf T}$、$b=(1,1)^{\mathsf T}/\sqrt2$、$c=(1,-i)^{\mathsf T}/\sqrt2$，直接算 $B$。再用有向面积核对相角；交换 $b,c$ 后哪些读数不变？

</div>

<div data-mb-exercise="ch22-ex02">

**练习 22.2（改三个相位与零可见度）。** 将三列分别乘 $e^{i\alpha},e^{i\beta},e^{i\gamma}$，逐项写出三个内积怎样变。再取 $a=(1,0)^{\mathsf T}$、$b=(0,1)^{\mathsf T}$、$c=(1,1)^{\mathsf T}/\sqrt2$，解释为什么不该对其三边相角取和。

</div>

<div data-mb-exercise="ch22-ex03">

**练习 22.3（三个线偏振可以积出负数）。** 令 $a_\alpha=(\cos\alpha,\sin\alpha)^{\mathsf T}$，计算机械轴角为 $(0,\pi/6,\pi/3)$ 以及 $(0,\pi/3,2\pi/3)$ 的两种 $B$。两个三重积都为零，为什么相角却不同？

</div>

<div data-mb-exercise="ch22-ex04">

**练习 22.4（互为共轭的分析顺序）。** 对例 22.2 的 $a,b,c$，算投影顺序 $b,c,a$ 与 $c,b,a$ 的场振幅及单臂强度。若参考光场为 $i a/2$，分别算叠加后的强度，判断能否用这次测量分辨次序。

</div>

<div data-mb-exercise="ch22-ex05">

**练习 22.5（小圆上的连续极限）。** 在偏振球上取 $0<\theta_0<\pi/2$，沿 $\theta=\theta_0$ 按增大的 $\phi$ 方向绕一周。用 (22.4) 算 $\oint\omega$，并算 $\theta_0=\pi/3$ 的值。解释把小圆等分后用短大圆弧连成多边形时，逐边相角的连续和为何趋于这一积分。

</div>
