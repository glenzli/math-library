# 第五章　端口从哪些 RC 模态读到留数

同一张 RC 网络可以有好几种衰减速率。对一个端口注入电流再在这个端口读电压，有的速率在阻抗里留下一个极点，有的速率完全看不见。若某处没有电容参与，该处电压还可能即时随电流变化。电导与电容矩阵决定可用的模态，端口矩阵决定它们以怎样的系数出现在读数里。

## 5.1 用电导矩阵给模态定标

沿用结点方程与功率约定，让电阻网络满足 $G\succ0$，电容矩阵仅假设 $C\succeq0$，两者都是实对称矩阵。给定第四章的无量纲端口矩阵 $B$，则 $C\dot v+Gv=Bi$、$u=B^{\mathsf T}v$。$G$、$C$、$v$、$i$ 和 $u$ 的单位分别为 S、F、V、A 和 V。取复频率 $s$，以 $\mathrm s^{-1}$ 计。将振幅乘 $e^{st}$ 代入方程，得到

$$
(G+sC)\widehat v=B\widehat i,\qquad \widehat u=B^{\mathsf T}\widehat v.
$$

当 $G+sC$ 可逆时，定义以 Ω 计的端口阻抗 $Z(s)=B^{\mathsf T}(G+sC)^{-1}B$。其中 $Z_{kk}(s)$ 是在其他端口不注入电流时，端口 $k$ 自己的电压与电流之比，称为驱动点阻抗。不同端口的交叉项是转移阻抗。复振幅使用与原变量相同的物理单位。

这里用 $G$ 而非 $C$ 来定标。设

$$
H=G^{-1/2}CG^{-1/2},\qquad z=G^{1/2}v,\qquad F=G^{-1/2}B.
$$

$H$ 实对称半正定，其特征值 $\theta$ 以 s 计，是时间常数。$G$ 的可逆性给出 $H\dot z+z=Fi$。记 $P_\theta$ 为 $H$ 到特征值 $\theta$ 的欧氏正交投影；若没有特征值零，则记 $P_0=0$。对每个 $\theta>0$，投影后的方程是 $\theta\frac{\mathrm d}{\mathrm dt}(P_\theta z)+P_\theta z=P_\theta Fi$，自由衰减率为 $1/\theta$。零特征值方向满足代数关系 $P_0z=P_0Fi$，即时由电流确定。若 $i(t)$ 连续可微，指定初值时只需满足这条代数关系在 $t=0$ 的版本，正特征值方向的初值可自由给定。逐投影用一阶常系数方程解出正特征值部分，两部分相加得到唯一的连续可微解。

## 5.2 矩阵留数为什么半正定

**定理 5.1（RC 多端口的谱部分分式）。** 记 $D_0=F^{\mathsf T}P_0F$，并对每个不同的正特征值 $\theta$ 令 $R_\theta=\theta^{-1}F^{\mathsf T}P_\theta F$。则

$$
Z(s)=D_0+\sum_{\theta>0}\frac{R_\theta}{s+1/\theta},
\qquad D_0\succeq0,\quad R_\theta\succeq0.
$$

上式在 $G+sC$ 可逆处成立，还给出阻抗的有理延拓。$D_0$ 以 Ω 计，留数矩阵 $R_\theta$ 以 $\Omega/\mathrm s$ 计。可能的极点 $-1/\theta$ 都是严格负的实数，且每个至多为简单极点。对任意复端口列向量 $w$ 及 $\operatorname{Re}s\ge0$，有 $\operatorname{Re}(w^*Z(s)w)\ge0$，其中星号为共轭转置。等号恰在 $Bw=0$ 时成立。

**证明。** 由 $G+sC=G^{1/2}(I+sH)G^{1/2}$ 和正交投影分解，

$$
Z(s)=F^{\mathsf T}(I+sH)^{-1}F
    =F^{\mathsf T}P_0F+\sum_{\theta>0}\frac{F^{\mathsf T}P_\theta F}{1+s\theta}.
$$

每一项的矩阵分子实对称，且 $w^*F^{\mathsf T}P_\theta Fw=\|P_\theta Fw\|^2\ge0$。除以正的 $\theta$ 并重写分母，便得留数形式。一个重复特征值只对应一个投影，因而只出现一次一次分母。若投影后的端口列全为零，该留数就是零，相应的奇点对输入输出关系可去。对于 $\operatorname{Re}s\ge0$，每个系数 $1/(1+s\theta)$ 的实部为 $(1+\theta\operatorname{Re}s)/|1+s\theta|^2>0$，零特征值项的系数为 $1$。因此总实部为零当且仅当每个 $P_\theta Fw=0$，包括 $\theta=0$ 的投影。投影加起来为恒等映射，这等价于 $Fw=0$，也等价于 $Bw=0$。

取 $s=0$，得到电阻网络的 $Z(0)=B^{\mathsf T}G^{-1}B$。当 $|s|\to\infty$ 时，所有带分母的项趋零，留下 $D_0$。若 $C\succ0$，没有零特征值，$D_0=0$。若 $C$ 有核，$D_0$ 仍可能为零，条件恰为 $P_0F=0$。对单个驱动点，$\theta$ 模态的留数是 $\|P_\theta G^{-1/2}b_k\|^2/\theta$。它为零，说明这个端口在该模态中既没有注入，也没有读数。交叉项则是两个投影列的内积除以 $\theta$，可取负值。

## 5.3 同一个网络的驱动点与交叉留数

回到例 2.2，两个对地电容均为 $1\,\mathrm F$，电导矩阵为 $\begin{pmatrix}2&-1\\-1&2\end{pmatrix}\mathrm S$。选两个对参考电势的端口，$B=I_2$。共同方向 $(1,1)^{\mathsf T}$ 和差异方向 $(1,-1)^{\mathsf T}$ 的速率分别为 $1\,\mathrm s^{-1}$ 和 $3\,\mathrm s^{-1}$。记 $\xi=s(1\,\mathrm s)$，用两个方向的正交投影得到

$$
Z(s)=\left(
 \frac{1}{2(\xi+1)}\begin{pmatrix}1&1\\1&1\end{pmatrix}
 +\frac{1}{2(\xi+3)}\begin{pmatrix}1&-1\\-1&1\end{pmatrix}
 \right)\Omega.
$$

同一个驱动点的两项系数都是 $1/2$。交叉阻抗中的第二个系数却是 $-1/2$，这仍是半正定留数矩阵的一项。若把两端口同时施加相同电流并读两电压之和，即改用单列 $b=(1,1)^{\mathsf T}$，整个差异模态消去，所得阻抗为 $2\Omega/(\xi+1)$。内部仍有速率 $3\,\mathrm s^{-1}$，只要从差异方向给初值就能在结点电压里看到它。

再取两处各自经电阻接到参考电势，$G=\operatorname{diag}(1,2)\,\mathrm S$。第一处有 $1\,\mathrm F$ 电容，第二处无电容，则 $C=\operatorname{diag}(1,0)\,\mathrm F$。仍用 $B=I_2$，阻抗变为 $\operatorname{diag}((\xi+1)^{-1},1/2)\,\Omega$。第二端口的电压即时等于它的电流乘 $1/2\,\Omega$，它正是常量项 $D_0$。因此，单凭网络里有电容，不能推断每个端口的高频阻抗都趋零。

## 习题

<div data-mb-exercise="plc-05-ex01">

**练习 5.1（两个不同的时间常数）。** 取 $G=\operatorname{diag}(2,8)\,\mathrm S$、$C=\operatorname{diag}(1,2)\,\mathrm F$、$B=I_2$。求时间常数、留数矩阵、直流和高频极限。

</div>

<div data-mb-exercise="plc-05-ex02">

**练习 5.2（看不见共同模态）。** 对 5.3 节的第一个算例改用单端口列 $b=(1,-1)^{\mathsf T}$。求其驱动点阻抗与直流值，指出哪个速率从读数中消失。

</div>

<div data-mb-exercise="plc-05-ex03">

**练习 5.3（零电容方向的初值）。** 沿用 5.3 节第二个模型。输入电流 $i(t)=(1,4t/(1\,\mathrm s))^{\mathsf T}\mathrm A$。若两结点初始电势均为零，求 $v(t)$。若指定第二结点初始电势为 $1\,\mathrm V$，判断有无连续且满足方程的轨迹。

</div>

<div data-mb-exercise="plc-05-ex04">

**练习 5.4（虚轴上的二次型）。** 对 5.3 节第一个模型取 $s=2\mathrm i\,\mathrm s^{-1}$，$\mathrm i^2=-1$。对无量纲复向量 $w=(1,\mathrm i)^{\mathsf T}$，用共同与差异两个投影算出 $\operatorname{Re}(w^*Z(s)w)$。

</div>

<div data-mb-exercise="plc-05-ex05">

**练习 5.5（重合的速率）。** 取 $G=\operatorname{diag}(1,4)\,\mathrm S$、$C=\operatorname{diag}(2,8)\,\mathrm F$、$B=I_2$。求 $Z(s)$，说明两个相同的时间常数为什么只给一个简单极点，并求留数矩阵的秩。

</div>
