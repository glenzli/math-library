# 第三十六章　四个行进方向，怎样给出方格 Ising 的精确压强

上一章的对偶关系能指出自对偶的位置，却不能独自决定那里有没有热力学奇点。本章再加一件有实质内容的工具：在方格上跟踪一个高温图沿东、北、西、南四个方向的转弯，把无限系统的配分函数化成一个四阶行列式的平均。最后的公式能在临界温度的两侧用同一方式计算，也可以复原一维线链与临界点的特殊值。下一章才会从它判定相变的奇异程度。

## 36.1　带转角相位的四方向矩阵

考虑零外场、最近邻铁磁方格 Ising，自旋 $\pm1$，一条横边在 Boltzmann 指数中的系数为 $K>0$，竖边为 $L>0$。记 $p(K,L)$ 为每格 $\log Z$ 的热力学极限，也就是以无量纲单位表示的压强。若物理自由能每格为 $f$，则 $p=-\beta f$，其中 $\beta$ 是逆温度。设
$$
 x=\tanh K,\quad y=\tanh L,\quad
 X=xe^{i\theta},\quad Y=ye^{i\phi},\quad B=e^{i\pi/4}.
$$
高温展开每条横边的权重是 $x$、竖边是 $y$。为把它编码成矩阵，规定每次走下一条边时乘它的权重和 Fourier 相位；不能立即折返，转过角 $\alpha$ 则额外乘 $e^{i\alpha/2}$。按东、北、西、南排列，以出发方向为行、下一步方向为列，对应符号矩阵为
$$
 T(\theta,\phi)=
 \begin{pmatrix}
 X & BY &0&\bar B\bar Y\\
 \bar BX&Y&B\bar X&0\\
 0&\bar BY&\bar X&B\bar Y\\
 BX&0&\bar B\bar X&\bar Y
 \end{pmatrix}.
 \tag{36.1}
$$
周期图上也可把边权和 Fourier 相位都记在出发方向上而不是下一步；两种放置用同一个可逆对角矩阵作相似变换，行列式不变。

**引理 36.1（一个基本格的谱多项式）。** 令 $P=\det(I-T)$，则
$$
 P=(1+x^2)(1+y^2)-2x(1-y^2)\cos\theta-2y(1-x^2)\cos\phi .
 \tag{36.2}
$$

**证明。** 按主子式展开 $\det(I-T)$。一阶给 $-(X+\bar X+Y+\bar Y)$。二阶中若两方向相邻，两个转角因子的乘积是 $B\bar B=1$，所以相邻主子式为零；相反方向的两项余下 $x^2$ 与 $y^2$。任意三个方向构成邻接路径；剥掉三个列权后，三阶主子式是 $1-1-1=-1$。乘回三列权和展开时的负号，给 $x^2(Y+\bar Y)+y^2(X+\bar X)$。四阶剥掉各列权后是循环矩阵，其四个特征值为 $1+B\zeta+\bar B\zeta^{-1}$，$\zeta^4=1$，即两个 $1+\sqrt2$ 和两个 $1-\sqrt2$，乘积为一。乘回列权得到 $x^2y^2$。合并各阶即 (36.2)。$\square$

## 36.2　取行列式平均前，不要遗失每格的常数

周期 Kac–Ward 压强公式是这里引用的已知定理：对平面双周期正权 Ising 图，每基本格的高温偶图配分函数取对数后，其体积极限是 $\frac12$ 倍的 Bloch 行列式对数的环面平均。方格基本格恰含一个顶点、一横一竖两条无向边；公式见 [Cimasoni 与 Duminil-Copin，Lemma 4.3](https://doi.org/10.1214/EJP.v18-2352)。有限环面并非简单保留一个平方根，各扇区的符号安排正是上章已分辨的区别。使用定理后，还要把高温展开中的每格 $2\cosh K\cosh L$ 乘回去。

用
$$
 b=\sinh(2K),\quad c=\sinh(2L),\quad A=\cosh(2K)\cosh(2L),
 \qquad S(\theta,\phi)=A-b\cos\theta-c\cos\phi .
$$
由 $1-x^2=(\cosh K)^{-2}$ 及双角公式，(36.2) 中 $P=(1-x^2)(1-y^2)S$。两常数与高温展开相消，得与 [Onsager 的精确解](https://doi.org/10.1103/PhysRev.65.117) 等价的积分
$$
 p(K,L)=\log2+\frac12\int_{[-\pi,\pi]^2}
              \log S(\theta,\phi)\,\frac{d\theta\,d\phi}{(2\pi)^2}.
 \tag{36.3}
$$
特别地，
$$
 S=m+b(1-\cos\theta)+c(1-\cos\phi),\qquad
 m=A-b-c=\frac{(1-bc)^2}{A+b+c}.
 \tag{36.4}
$$
第二式由 $A^2=(1+b^2)(1+c^2)$ 得到。这个形式显示 $S\ge0$，只在 $bc=1$ 且两个角同时为零处等于零。沿正耦合的固定比例温度路径，$bc$ 随逆温度严格从零增加到无穷，因此候选临界温度唯一。零点附近 $S$ 与 $\theta^2+\phi^2$ 同阶（在临界点固定参数时），所以对数奇性可积；离临界曲线时 $S$ 一致离开零，$\log S$ 在参数小邻域有一致收敛的解析展开，故压强实解析。到底在曲线上丢失哪一阶可微性，不能仅凭被积函数有一个零来判断。

## 36.3　把一个角积分掉，核对一维极限和临界值

若 $u\ge v>0$，环平均满足
$$
 \int_{-\pi}^{\pi}\log(u-v\cos\phi)\frac{d\phi}{2\pi}
       =\log\frac{u+\sqrt{u^2-v^2}}{2}.
 \tag{36.5}
$$
对 $u>v$，令 $r=v/(u+\sqrt{u^2-v^2})$；括号可分解为 $(u+\sqrt{u^2-v^2})|1-r e^{i\phi}|^2/2$，而 $\log|1-r e^{i\phi}|$ 的 Fourier 级数常数项为零。$u=v$ 时由 $u\downarrow v$ 的单调极限和 $\log|\phi|$ 的可积性得到同式。将 $u=A-b\cos\theta$、$v=c$ 代入 (36.5)，就得到 (36.3) 的一维计算形式。若横耦合为零，$u=\cosh 2L$、$v=\sinh 2L$，从而 $p(0,L)=\log(2\cosh L)$，与独立线链相同。

**命题 36.2（各向同性临界压强的数值）。** 令 $K_c=\frac12\log(1+\sqrt2)$，$\mathcal G=\sum_{n\ge0}(-1)^n/(2n+1)^2$ 为 Catalan 常数，则
$$
 p(K_c,K_c)=\tfrac12\log 2+\frac{2\mathcal G}{\pi}.
 \tag{36.6}
$$

**证明。** 设 $s=\sinh2K$，各向同性时 (36.5) 将压强写成
$$
 \tfrac12\log(2s)+\frac1{2\pi}\int_0^\pi\operatorname{arcosh}(s+s^{-1}-\cos\theta)\,d\theta .
$$
在 $s=1$，被积函数等于 $2\operatorname{arsinh}(\sin(\theta/2))$。对 $0\le t\le1$ 写 $F(t)=\int_0^{\pi/2}\operatorname{arsinh}(t\sin u)\,du$；微分并令 $v=\cos u$，得 $F'(t)=\int_0^1(1+t^2-t^2v^2)^{-1/2}dv=\arctan(t)/t$（在 $t=0$ 连续为一）。积分 $\arctan(t)/t$ 的幂级数可逐项进行，因为积分后的绝对和有限；故 $F(1)=\mathcal G$，换回 $\theta$ 即得。$\square$

## 习题

<div data-mb-exercise="ch36-ex01">

**36.1　转角相位怎样影响相邻方向。** 验证东转北、北转东在 (36.1) 中的两个相位，算出任一个相邻二阶主子式和任一个相反二阶主子式。再说明为什么直接把三个方向的列权拿出去后会得 $-1$。

</div>

<div data-mb-exercise="ch36-ex02">

**36.2　被积函数何时真正碰到零。** 用双曲函数恒等式证明 (36.4)，并直接用极坐标给出临界点附近 $\log S$ 的绝对可积估计。

</div>

<div data-mb-exercise="ch36-ex03">

**36.3　一条方向断开后有没有残余常数。** 用 (36.5) 计算 $K=0,L\ge0$ 的压强，再用一维周期 Ising 的二阶转移矩阵独立核对。

</div>

<div data-mb-exercise="ch36-ex04">

**36.4　各向异性的对偶应该把方向换过去。** 定义 $(K',L')=(L^*,K^*)$，其中 $\sinh(2K)\sinh(2K^*)=1$，$L$ 类似。直接用 (36.3) 推出 $p(K,L)-p(K',L')=\frac12\log(bc)$。

</div>

<div data-mb-exercise="ch36-ex05">

**36.5　为何临界压强会出现 Catalan 常数。** 从 (36.5) 出发把正方格临界压强写成单积分，推导 $F'(t)=\arctan(t)/t$ 并说明积分和幂级数互换的理由。

</div>

[查看习题解答](SOLUTIONS.md#第三十六章)
