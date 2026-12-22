# 第九章　偏振球转一整圈，振幅为什么可能变号

第四章算出，一块无损波片能绕偏振球的一条轴转动。现在倒过来问：球上的每个旋转都能这样拼出来吗？如果两套器件对球上的每一点都举出同样的结果，它们是否一定给出同样的复振幅？第二个问题要把球坐标里被消去的公共相位重新拿出来；有参照光时，这个信息仍然可能影响读数。

## 9.1 用三个矩阵表示球里的三个方向

沿用第三、四章的约定 $2J_{xy}=S_2-iS_3$。对非零光令 $\rho=J/\operatorname{tr}J$ 为归一化相干矩阵，$\boldsymbol s=(s_1,s_2,s_3)$ 为 Stokes 球坐标。记
$$
\sigma_1=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
\sigma_2=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
\sigma_3=\begin{pmatrix}0&-i\\i&0\end{pmatrix}.
$$
这三个 Pauli 矩阵按本书的 Stokes 轴顺序排列；于是
$$
\rho=\tfrac12(I+\boldsymbol s\cdot\boldsymbol\sigma),\qquad
\boldsymbol s\cdot\boldsymbol\sigma=\sum_{j=1}^3 s_j\sigma_j.
$$
矩阵乘法给出 $\sigma_j^2=I$，以及 $\sigma_1\sigma_2=i\sigma_3$ 和其循环排列；颠倒不同的两个因子时变号。因此对实向量 $\boldsymbol x,\boldsymbol y$，
$$
(\boldsymbol x\cdot\boldsymbol\sigma)(\boldsymbol y\cdot\boldsymbol\sigma)
=(\boldsymbol x\cdot\boldsymbol y)I+i(\boldsymbol x\times\boldsymbol y)\cdot\boldsymbol\sigma. \tag{9.1}
$$
点积用在同轴分量上，叉积用在不同轴分量上。以后只需这条式子便可整理连乘。

**命题 9.1（行列式为一的 Jones 矩阵）。** 设 $SU(2)=\{U:U^\dagger U=I,\det U=1\}$。其中每个矩阵唯一写成
$$
U=aI-i\boldsymbol b\cdot\boldsymbol\sigma,\qquad
a\in\mathbb R,\quad \boldsymbol b\in\mathbb R^3,\quad a^2+|\boldsymbol b|^2=1. \tag{9.2}
$$
对一般的 $2\times2$ 幺正矩阵，乘一个适当的公共相位后就可使行列式为一，而它在归一化相干矩阵上的共轭作用不变。

**证明。** 对行列式为一的 $2\times2$ 幺正矩阵，将伴随矩阵给出的逆和共轭转置相比较，可写成 $\begin{pmatrix}u&v\\-\overline v&\overline u\end{pmatrix}$，其中 $|u|^2+|v|^2=1$。逐项比较（9.2），得 $a=\operatorname{Re}u,b_1=-\operatorname{Im}u,b_2=-\operatorname{Im}v,b_3=-\operatorname{Re}v$，并验证归一化。反过来，从任意满足归一化的实系数按（9.2）写出矩阵，它恰有这个形式，故属于 $SU(2)$。一般幺正矩阵的行列式绝对值是一，选择相位因子使其平方与原行列式之积为一即可。共轭 $U\rho U^\dagger$ 里的两个相位互相抵消。

## 9.2 球上的旋转为什么有两个振幅代表

**定理 9.2（Jones 旋转的双覆盖）。** 对（9.2）中的 $U$，共轭在 Stokes 向量上给出
$$
R_U\boldsymbol s
=(a^2-|\boldsymbol b|^2)\boldsymbol s
+2(\boldsymbol b\cdot\boldsymbol s)\boldsymbol b
+2a\,\boldsymbol b\times\boldsymbol s. \tag{9.3}
$$
它是三维保取向的正交变换。给定任何 $R\in SO(3)$，恰有两个 $U\in SU(2)$ 产生 $R$，二者相差一个负号；在 $R$ 的足够小邻域内，这两个代表可以各自连续地选择。

**证明。** 展开 $U(\boldsymbol s\cdot\boldsymbol\sigma)U^\dagger$，用（9.1）相消单位矩阵项，并用
$$
(\boldsymbol b\cdot\boldsymbol\sigma)(\boldsymbol s\cdot\boldsymbol\sigma)(\boldsymbol b\cdot\boldsymbol\sigma)
=\big(2(\boldsymbol b\cdot\boldsymbol s)\boldsymbol b-|\boldsymbol b|^2\boldsymbol s\big)\cdot\boldsymbol\sigma,
$$
即可得到（9.3）。若 $\boldsymbol b=0$，$U=\pm I$，映射为恒等。否则写 $a=\cos(\delta/2)$、$\boldsymbol b=\sin(\delta/2)\boldsymbol n$，其中 $|\boldsymbol n|=1$，例如取 $0<\delta/2<\pi$ 及 $\boldsymbol n=\boldsymbol b/|\boldsymbol b|$。把 $\boldsymbol s$ 分成平行与垂直于 $\boldsymbol n$ 的分量，平行分量原样保留，垂直分量变成
$$
\cos\delta\,\boldsymbol s_\perp+\sin\delta\,\boldsymbol n\times\boldsymbol s_\perp.
$$
这就是绕 $\boldsymbol n$ 的右手旋转。

每个 $R\in SO(3)$ 都有一个固定单位方向：奇数维正交矩阵至少有一个实特征值，实特征值为 $\pm1$，而非实共轭特征值成对且乘积为 $1$，再结合行列式为 $1$ 即得特征值 $1$。在对应垂直平面上，$R$ 保向且正交，故是一个平面旋转。取上面的半角 $a,\boldsymbol b$ 便给出一个代表。共轭作用的复合对应矩阵乘法；要使 $R_U$ 恒等，必须同时与三个 Pauli 矩阵交换。与 $\sigma_1$ 交换使 $U$ 对角，再与 $\sigma_2$ 交换使两个对角值相等。行列式为一，故只有 $I$ 和 $-I$ 在核中。于是同一旋转的代表恰是一对 $U,-U$。

最后在恒等旋转附近，由（9.3）有 $a^2=(1+\operatorname{tr}R)/4>0$，选择 $a$ 的正、负平方根各给一个连续分支。向量 $\boldsymbol b$ 可由 $R-R^\top$ 所代表的叉积矩阵 $4a[\boldsymbol b]_\times$ 唯一读出，故两个分支都连续。任意别处可先左乘已知旋转的逆，归到恒等附近，再把所选 Jones 代表乘回去。这证明了局部也确有两张分支。

对归一化相干矩阵，$U$ 与 $-U$ 都给 $U\rho U^\dagger$，所以 Stokes 读数不能区别二者。沿固定轴把延迟角从零连续增加到 $2\pi$，球上的旋转回到恒等，而选定的行列式为一的矩阵从 $I$ 到了 $-I$；再多转一圈才回到 $I$。一般波片的公共相位可能另有贡献，不能把这条半角结论误说成所有器件在绝对振幅上必然变号。

## 9.3 只用两条固定轴，怎样合成一个任意转动

**命题 9.3（三段波片合成）。** 设 $R_j(\delta)$ 表示绕第 $j$ 根 Stokes 轴的右手转动，则对任意 $R\in SO(3)$，可取
$$
R=R_1(\alpha)R_2(\beta)R_1(\gamma).
$$
在理想模型里，这三个因子分别可用第四章的线性波片实现，轴角只需在 $0,\pi/4$ 两个取值中选择，延迟角可分别设置。

**证明。** 令 $\boldsymbol n=R\boldsymbol e_1$。因为 $R_2(\beta)\boldsymbol e_1=(\cos\beta,0,-\sin\beta)$，再作用 $R_1(\alpha)$ 得
$$
(\cos\beta,\ \sin\alpha\sin\beta,\ -\cos\alpha\sin\beta).
$$
可先取 $\beta\in[0,\pi]$ 使第一坐标正确，再用 $\alpha$ 匹配平面中剩余的两个坐标；若 $\sin\beta=0$，后两项都为零，可以任取 $\alpha$。于是 $(R_1(\alpha)R_2(\beta))^{-1}R$ 固定 $\boldsymbol e_1$，故是在其垂直平面内的某个保向旋转 $R_1(\gamma)$。第四章的命题 4.3 给 $\theta=0$ 对应第一轴、$\theta=\pi/4$ 对应第二轴，所以用三个可设延迟的理想波片即得。

**例题 9.4（怎样绕不在线性波片轴平面里的第三轴）。** 因 $R_1(\pi/2)\boldsymbol e_2=\boldsymbol e_3$，
$$
R_3(\delta)=R_1(\pi/2)R_2(\delta)R_1(-\pi/2).
$$
按光束穿过的次序，应先放右边的 $R_1(-\pi/2)$，再放中间的 $R_2(\delta)$，最后放左边的 $R_1(\pi/2)$。这里的合成目标是 Stokes 球旋转；实际公共相位没有被这三个球上转动指定。

## 习题

[查看本章题解](SOLUTIONS.md#第九章)

<div data-mb-exercise="ch09-ex01">

**9.1** 求 $U=(I-i\sigma_3)/\sqrt2$ 产生的球旋转。以 $u=(1,0)^T$ 核对它的 Jones 输出及输出的三个 Stokes 坐标。

</div>

<div data-mb-exercise="ch09-ex02">

**9.2** 令 $A=-i\sigma_1$、$B=-i\sigma_2$。比较 $AB$ 和 $BA$ 的 Jones 矩阵、二者作用于 Stokes 球的结果，并说明它们的顺序为何在球上看不出、在和固定参照光干涉时却可能看得出。

</div>

<div data-mb-exercise="ch09-ex03">

**9.3** 设 $u$ 为单位 Jones 输入，$U$ 为幺正，固定参照光的振幅为 $Uu$。对样品输出 $e^{i\phi}Uu$，比较样品支路自身的归一化相干矩阵和合束强度 $\|Uu+e^{i\phi}Uu\|^2$。

</div>

<div data-mb-exercise="ch09-ex04">

**9.4** 构造一个旋转，把 $\boldsymbol e_1,\boldsymbol e_2,\boldsymbol e_3$ 分别送到 $\boldsymbol e_3,\boldsymbol e_1,\boldsymbol e_2$。只用绕前两轴的旋转给出分解，并写出对应的波片通过次序。

</div>

<div data-mb-exercise="ch09-ex05">

**9.5** 在（9.2）中取 $a=1/2,\ \boldsymbol b=(1,1,1)/2$。求转轴与角度，并以（9.3）计算三个正坐标轴的像。若把 $(a,\boldsymbol b)$ 整体变号，有什么变化？

</div>
