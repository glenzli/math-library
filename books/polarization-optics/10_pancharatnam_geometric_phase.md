# 第十章　偏振回到了原点，干涉条纹为什么没有回去

让光的偏振依次经过球面上的几个方向，最后回到原来的偏振。只测最后的 Stokes 坐标，看不出它走过哪条路；若将它和一路保持原偏振的参照光合在一起，干涉条纹却可能移动。这个移动不需要某个 Jones 向量的绝对相位有意义：首尾相接的几次重叠会自己抵消各点的任意相位选取。

## 10.1 三次复重叠合成一个相位

以下只取单位强度的纯偏振，用复单位列向量 $u_j$ 表示；给每个 $u_j$ 乘任意单位模数，不改变偏振本身。记 $\Pi_j=u_j u_j^\dagger=(I+\boldsymbol s_j\cdot\boldsymbol\sigma)/2$，沿用第九章的 Pauli 矩阵顺序。内积的复数约定是 $\langle u,v\rangle=u^\dagger v$，对第二变量线性。

**命题 10.1（三点闭链乘积）。** 定义
$$
B_{123}=\langle u_1,u_2\rangle\langle u_2,u_3\rangle\langle u_3,u_1\rangle .
$$
$B_{123}$ 不依赖各个代表的相位选择，且
$$
B_{123}=\frac{1+\boldsymbol s_1\cdot\boldsymbol s_2
                  +\boldsymbol s_2\cdot\boldsymbol s_3
                  +\boldsymbol s_3\cdot\boldsymbol s_1
                  +i(\boldsymbol s_1\times\boldsymbol s_2)\cdot\boldsymbol s_3}{4}. \tag{10.1}
$$
反转次序会使其变为共轭值。若各对偏振都不正交，定义闭链相位 $\arg B_{123}$（模 $2\pi$）；若有一对正交，$B_{123}=0$，这个相位没有定义。

**证明。** 各代表的相位在乘积里各以正、负符号出现一次，所以抵消。由秩一矩阵的连乘和取迹，$B_{123}=\operatorname{tr}(\Pi_1\Pi_2\Pi_3)$。展开三个 $(I+\boldsymbol s_j\cdot\boldsymbol\sigma)$ 的乘积；线性项无迹，二次项用（9.1）给两两点积，三次项用（9.1）给 $2i(\boldsymbol s_1\times\boldsymbol s_2)\cdot\boldsymbol s_3$ 的迹。再加上 $\operatorname{tr}I=2$ 并除以 $8$，恰得（10.1）。同理，两投影的迹给
$$
|\langle u_i,u_j\rangle|^2=\frac{1+\boldsymbol s_i\cdot\boldsymbol s_j}{2}.
$$
所以正交 Jones 向量恰对应球上对跖点，给零乘积。反转次序把每个内积换成相应的共轭，故整个乘积也取共轭。

这个复数有直接的干涉解释。让 $u_1$ 依次通过 $\Pi_2,\Pi_3,\Pi_1$，最终输出为 $A u_1$，其中 $A=\langle u_1,u_3\rangle\langle u_3,u_2\rangle\langle u_2,u_1\rangle=\overline{B_{123}}$。最后的归一化偏振在 $A\ne0$ 时回到起点，但合束参照 $e^{i\phi}u_1$ 后，强度为
$$
1+|A|^2+2\operatorname{Re}(e^{-i\phi}A).
$$
因此正方向投影链的振幅相位是 $-\arg B_{123}$，不等于偏振态本身的一个“绝对相位”。反走 $1\to3\to2\to1$ 才给 $A=B_{123}$。

## 10.2 把闭链分成越来越短的小段

**命题 10.2（连续闭合路径的相位极限）。** 给定分段 $C^2$ 的单位 Jones 路径 $u(t)$、$0\le t\le T$，假设首末偏振相同，允许 $u(T)=e^{i\chi}u(0)$。对分割 $0=t_0<\cdots<t_m=T$（包括各个分段点），令
$$
B_\mathcal P=\langle u(T),u(0)\rangle
              \prod_{j=0}^{m-1}\langle u(t_j),u(t_{j+1})\rangle.
$$
网格趋细时，
$$
B_\mathcal P\longrightarrow
 \langle u(T),u(0)\rangle\exp\!\left(\int_0^T u(t)^\dagger\dot u(t)\,dt\right). \tag{10.2}
$$
右边模为 $1$，并且对每一点的相位选取不变（新的代表也取分段光滑）。

**证明。** 因单位范数条件，$u^\dagger\dot u$ 是纯虚数。对每一小段，
$$
\langle u(t_j),u(t_{j+1})\rangle
=1+u(t_j)^\dagger\dot u(t_j)(t_{j+1}-t_j)+O((t_{j+1}-t_j)^2).
$$
分割包含各分段点，故在各段上可用共同的余项界。网格足够细时，所有这些数都在 $1$ 附近，可用在那里连续的复对数，且 $\log(1+w)=w+O(|w|^2)$。对数的和趋于积分，因为步长平方之和不超过 $T$ 乘最大步长。取指数、再乘闭合的最后一个内积即得（10.2）。后一个内积模为 $1$，而指数也是纯相位；每个有限乘积中的相位已经按闭链次序抵消，所以极限也不依赖选取。

## 10.3 半个有向球面积从哪里来

**定理 10.3（球面路径的半面积公式）。** 对偏振球任一分段光滑闭路，若它在去掉南极 $-\boldsymbol e_1$ 的球面图内且围成有向区域 $\Sigma$ 也在此图内，则（10.2）的闭链相位为
$$
\gamma=\frac12\operatorname{Area}_{\rm or}(\Sigma)
\quad\text{模 }2\pi. \tag{10.3}
$$
对三点互不对跖、最短大圆弧围出的有向三角形 $1\to2\to3\to1$，在同一图内其闭链相位就是 $\arg B_{123}$。

**证明。** 用球面坐标
$$
\boldsymbol s=(\cos\theta,\ \sin\theta\cos\varphi,\ \sin\theta\sin\varphi)
$$
并选 $u=(\cos(\theta/2), e^{i\varphi}\sin(\theta/2))^T$。它在整个去南极图内可选成单值光滑代表：第一项为 $\sqrt{(1+s_1)/2}$，第二项为 $(s_2+i s_3)/\sqrt{2(1+s_1)}$。在北极无需依赖方位角 $\varphi$。对该代表，
$$
\frac1i\,u^\dagger du=\sin^2(\theta/2)\,d\varphi
=\frac{s_2\,ds_3-s_3\,ds_2}{2(1+s_1)}.
$$
因为首末代表相同，式（10.2）的相位是这个一形式沿路径的积分。它的外微分是 $\tfrac12\sin\theta\,d\theta\wedge d\varphi$，为按外向法线定向的球面积形式的一半（在北极用光滑延拓）。Stokes 定理便给（10.3）。

再说明为何最短大圆边可以只用两端的重叠。对两端 Jones 代表 $u,v$，先给 $v$ 重新定相位，使 $\langle u,v\rangle=r>0$ 为实数。若 $r=1$ 可取常值路径；若 $r<1$，令 $w=(v-ru)/\sqrt{1-r^2}$，则 $u,w$ 正交且单位。沿
$$
u(s)=\cos s\,u+\sin s\,w,\qquad 0\le s\le\arccos r,
$$
有 $u(s)^\dagger \dot u(s)=0$。在 $u,w$ 坐标下 Stokes 点是 $(\cos 2s,\sin 2s,0)$，所以沿最短大圆走了 $2\arccos r<\pi$；换回原坐标只作一个球旋转（第九章）。同一段上任何相邻细分点的重叠都为正实数，因为它们的参数差小于 $\pi/2$。于是沿每条边连续选择这种代表，三边所积累的首末代表相位差等于 $-\arg B_{123}$：每次到下一顶点，正重叠条件迫使它补上该边端点重叠原相位的负值。最后的闭合重叠因此为 $e^{i\arg B_{123}}$，而三段积分均为零。用（10.2）即知闭链相位为 $\arg B_{123}$，再用半面积公式完成证明。

**例题 10.4（八分之一球面）。** 取 $\boldsymbol s_1=\boldsymbol e_1,\boldsymbol s_2=\boldsymbol e_2,\boldsymbol s_3=\boldsymbol e_3$，依次沿短弧围成正向球八分面。有 $\operatorname{Area}_{\rm or}=\pi/2$，所以闭链相位是 $\pi/4$；直接代入（10.1）也得 $B=(1+i)/4$。若让光按 $1\to2\to3\to1$ 逐次实际通过投影，最终复振幅相位却是 $-\pi/4$，因为此时振幅乘积是 $\overline B$。哪一个相位带正号，必须连同内积约定、路径次序及参照方式说明。

## 延伸阅读

偏振态闭环干涉的原始工作见 [S. Pancharatnam, Generalized theory of interference, Part I](https://repository.ias.ac.in/31456/)；球面三角形与相位的关系也可参读 [M. V. Berry, The Adiabatic Phase and Pancharatnam's Phase for Polarized Light](https://michaelberryphysics.wordpress.com/wp-content/uploads/2013/07/berry167.pdf)。不同资料可能把投影振幅的相位或其共轭称作几何相位，应先对齐定义再比较符号。

## 习题

[查看本章题解](SOLUTIONS.md#第十章)

<div data-mb-exercise="ch10-ex01">

**10.1** 取 $u_1=(1,0)^T,\ u_2=(0,1)^T,\ u_3=(1,1)^T/\sqrt2$。求 $B_{123}$ 并解释这时为什么不能给闭链指定相位，也不能把“没有振幅”当作零相移。

</div>

<div data-mb-exercise="ch10-ex02">

**10.2** 对例题 10.4 的八分面取代表 $u_1=(1,0)^T,\ u_2=(1,1)^T/\sqrt2,\ u_3=(1,i)^T/\sqrt2$。用内积直接确认三个 Stokes 方向与闭链相位，并比较正、逆两条投影路径的振幅。

</div>

<div data-mb-exercise="ch10-ex03">

**10.3** 三组 Stokes 向量都在 $\theta=\pi/2$ 的纬线上，方位角依次为 $0,2\pi/3,4\pi/3$。求 $B_{123}$ 和闭链相位；说明为什么每个成对重叠的模不为零，闭链仍可能给负实数。

</div>

<div data-mb-exercise="ch10-ex04">

**10.4** 沿 $\theta=\pi/3$ 的纬线取 $\varphi:0\to2\pi$ 一圈，分别用连接一形式及球冠面积求相位。若把每个 Jones 代表改为 $e^{-i\varphi}u(\varphi)$，说明积分本身怎样变、模 $2\pi$ 的结果怎样变。

</div>

<div data-mb-exercise="ch10-ex05">

**10.5** 参照仍是初始的八分面 $u_1$ 光束。分别让样品走 $1\to2\to3\to1$ 和 $1\to3\to2\to1$，并以 $e^{i\pi/2}u_1$ 作同一参照与末态合束。求两种强度；若不合束，只检偏样品末态，能区分两者吗？

</div>
