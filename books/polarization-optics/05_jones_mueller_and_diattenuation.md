# 第五章　部分偏振片怎样同时改变强度和偏振

第四章的理想偏振片只留下一个分量，理想波片则不丢掉任何分量。真实的透射也可能在两者之间：两个正交方向都能通过，但强度分别只剩原来的全部和四分之一。这样的元件照到无偏振光上，会让光变得部分偏振；换一束本来更偏向弱透射轴的光，它却可能把两方向的强度恰好拉平。要把这两种情形算在一起，先保留强度这个尺度，再看输出 Stokes 向量的偏振部分。归一化之前是实矩阵，归一化之后一般不是一次旋转。

## 5.1 从振幅的复矩阵换到强度的实坐标

沿用第三章的符号，$J$ 是二阶厄米正半定相干矩阵，$S=(S_0,S_1,S_2,S_3)^{\mathsf T}$ 是未归一化 Stokes 向量，特别是 $S_3=-2\operatorname{Im}J_{xy}$。引入四个厄米矩阵
$$
B_0=I_2,\qquad
B_1=\begin{pmatrix}1&0\\0&-1\end{pmatrix},\qquad
B_2=\begin{pmatrix}0&1\\1&0\end{pmatrix},\qquad
B_3=\begin{pmatrix}0&-\mathrm i\\\mathrm i&0\end{pmatrix}.
$$
式（3.2）恰为 $J=\tfrac12\sum_{j=0}^3 S_jB_j$。直接乘矩阵而后取迹，得 $\operatorname{tr}(B_iB_j)=2$ 当 $i=j$、为零当 $i\ne j$，故 $S_j=\operatorname{tr}(B_jJ)$。

**命题 5.1（Jones 诱导的 Mueller 矩阵）。** 对每个固定的复二阶 Jones 矩阵 $T$，取 $J'=TJT^\dagger$，则 Stokes 输出满足 $S'=M(T)S$，其中
$$
M(T)_{ij}=\frac12\operatorname{tr}(B_i T B_j T^\dagger)
\qquad (i,j=0,1,2,3).
\tag{5.1}
$$
矩阵 $M(T)$ 是实矩阵，称为 $T$ 对应的 Mueller 矩阵。若先过 $T_1$ 再过 $T_2$，则 $M(T_2T_1)=M(T_2)M(T_1)$。若 $T$ 乘公共相位 $e^{\mathrm i\varphi}$，其 Mueller 矩阵不变。

**证明。** 代入 $J$ 的基展开，再用 $S_i'=\operatorname{tr}(B_iJ')$ 即得（5.1）。$B_i$ 和 $T B_j T^\dagger$ 都是厄米矩阵；两个厄米矩阵 $C,D$ 的乘积虽未必厄米，仍有 $\overline{\operatorname{tr}(CD)}=\operatorname{tr}(DC)=\operatorname{tr}(CD)$，所以系数确为实数。串接时，输出是 $T_2T_1 J T_1^\dagger T_2^\dagger$，和依次用两个实矩阵作用在 $S$ 上完全相同。因四个 $B_j$ 张成厄米矩阵的实线性空间，得到矩阵乘法式。公共相位在共轭转置一侧有相反符号，正好抵消。

这条公式不要求有一根固定 Jones 振幅能代表全部入射光；它只要求每个参与平均的振幅样本都受同一个 $T$ 作用。至于各种实矩阵是否都能由这种方式实现，命题并未作断言。

## 5.2 两个主轴不同的透射率怎样改变偏振球

令 $\tau_x,\tau_y\in[0,1]$ 分别为两正交轴的**强度**透射率，取透射振幅的相对相位为零，即
$$
T=\operatorname{diag}(\sqrt{\tau_x},\sqrt{\tau_y}).
$$
这样的理想元件只作差别衰减，也叫二向衰减片。相同的两轴透射率配上非零相对相位，还需要叠加第四章的波片作用。若 $\tau_x+\tau_y>0$，记
$$
\bar\tau=\frac{\tau_x+\tau_y}{2},\qquad
d=\frac{\tau_x-\tau_y}{\tau_x+\tau_y},\qquad
c=\frac{2\sqrt{\tau_x\tau_y}}{\tau_x+\tau_y}=\sqrt{1-d^2}.
$$
这里 $d$ 有符号，以 $x,y$ 轴的约定为准。两透射率都为零时没有输出，不能归一化。

**命题 5.2（差别衰减公式）。** 上述元件给出
$$
S'_0=\bar\tau(S_0+dS_1),\quad
S'_1=\bar\tau(dS_0+S_1),\quad
S'_2=\bar\tau c S_2,\quad S'_3=\bar\tau c S_3 .
\tag{5.2}
$$
若入射、输出均非零，写 $\boldsymbol s=\boldsymbol S/S_0$、$\boldsymbol s'=\boldsymbol S'/S'_0$，则
$$
s'_1=\frac{s_1+d}{1+d s_1},\qquad
(s'_2,s'_3)=\frac{\sqrt{1-d^2}}{1+d s_1}(s_2,s_3),
\tag{5.3}
$$
并有
$$
1-\|\boldsymbol s'\|^2
=\frac{(1-d^2)(1-\|\boldsymbol s\|^2)}{(1+d s_1)^2}.
\tag{5.4}
$$

**证明。** 直接计算 $J'=TJT^\dagger$，两个对角元分别乘 $\tau_x,\tau_y$，非对角元乘 $\sqrt{\tau_x\tau_y}$，代回定义 3.3 得（5.2）。输出非零时，$S'_0>0$，即 $1+d s_1>0$，相除得到（5.3）。在求 $1-\|\boldsymbol s'\|^2$ 时，使用 $(1+d s_1)^2-(s_1+d)^2=(1-d^2)(1-s_1^2)$，再减掉横向两项即得（5.4）。所以若两轴都透光，非零纯态仍在球面，球内态仍留在球内；若只有一轴透光，任何非零输出在球面。相同衰减 $d=0$ 仅缩减强度，球坐标不动。这并不代表每一次差别衰减都增大偏振度，球内的点可以向球心移动，也可以远离球心。

**例 5.3（同一片元件，偏振度朝相反方向变）。** 取 $\tau_x=1,\tau_y=1/4$，故 $\bar\tau=5/8,d=3/5$。无偏振的入射使 $\boldsymbol s'= (3/5,0,0)$，透射强度比为 $5/8$。若输入改成 $\boldsymbol s=(-3/5,0,0)$，即总强度中 $1/5$ 在 $x$、$4/5$ 在 $y$，衰减后两分量各剩原总强度的 $1/5$，得到 $\boldsymbol s'=0$，此时有光且透射强度比为 $2/5$。这不是由相位乱掉造成的：原矩阵已经是对角的，只是对角元比例被改变。

## 5.3 任意确定元件的透过上下限

**定理 5.4（主透射率）。** 设 $T$ 为固定 Jones 矩阵，令 $\tau_1\ge\tau_2\ge0$ 为 $T^\dagger T$ 的两个特征值。对任意非零入射相干矩阵 $J$，有
$$
\tau_2\le \frac{\operatorname{tr}(TJT^\dagger)}{\operatorname{tr}J}\le\tau_1 .
\tag{5.5}
$$
上下界可分别用对应特征向量的纯态取到。元件对所有输入都不增加总强度，当且仅当 $\tau_1\le1$。存在幺正 $U,V$ 使
$$
T=U\operatorname{diag}(\sqrt{\tau_1},\sqrt{\tau_2})V^\dagger .
\tag{5.6}
$$

**证明。** 取 $T^\dagger T$ 的正交单位特征向量 $v_1,v_2$。由迹的循环性，输出总强度等于 $\operatorname{tr}(T^\dagger T J)=\tau_1 v_1^\dagger Jv_1+\tau_2 v_2^\dagger Jv_2$。两个通道读数均非负，和是 $\operatorname{tr}J>0$。故强度比是 $\tau_1,\tau_2$ 的凸组合，得（5.5）。对 $J=v_i v_i^\dagger$ 只保留对应项，验证了等号以及无增益的必要性与充分性。为证（5.6），令 $V$ 的列为 $v_1,v_2$。对 $\tau_i>0$，令 $u_i=Tv_i/\sqrt{\tau_i}$，这些向量正交归一，因为 $(Tv_j)^\dagger Tv_i=v_j^\dagger T^\dagger T v_i=\tau_i v_j^\dagger v_i$。对零特征值，$Tv_i=0$，用补成正交基的向量作 $u_i$，由此构造幺正 $U$。对基向量逐一比较即得分解。

公式（5.6）先选输入主轴，再作差别衰减，最后改变输出方向，只是确定矩阵的等价分解，不是说现有元件内部一定按此顺序有三层。确定元件还满足 $\det J'=|\det T|^2\det J$；因此非零纯态经过任何固定 $T$ 只会成为另一个纯态或无光，不能单靠这个过程成为非纯态。关于确定元件对不同入射偏振度的作用，参见 [Lu 与 Chipman 的原始论文《Mueller matrices and the degree of polarization》](https://www.sciencedirect.com/science/article/abs/pii/S0030401897005543)。本章的（5.6）是 Jones 矩阵的奇异值分解，不是对一般退偏 Mueller 矩阵的分解。

## 习题

[查看本章题解](SOLUTIONS.md#第五章)

<div data-mb-exercise="ch05-ex01">

**练习 5.1。** 取 $J=\begin{pmatrix}3&1-\mathrm i\\1+\mathrm i&1\end{pmatrix}$，令强度透射率为 $\tau_x=3/4,\tau_y=1/4$。求输出 $S'_0$、归一化 Stokes 向量和偏振度，并用行列式核对（5.4）。

</div>

<div data-mb-exercise="ch05-ex02">

**练习 5.2。** 两轴透射率均正，并且 $0<d<1$。求所有使输出恰好非偏振的非零输入的归一化 Stokes 向量及透射强度比，并判断其中有无纯态。

</div>

<div data-mb-exercise="ch05-ex03">

**练习 5.3。** 令 $T=2^{-1/2}\begin{pmatrix}1&1\\-1/2&1/2\end{pmatrix}$。不用直接计算各检偏通道，求最大、最小总强度透射率以及能达到它们的单位输入。它能否使非零输入完全无光？

</div>

<div data-mb-exercise="ch05-ex04">

**练习 5.4。** 第一片的强度透射率为 $0<\tau_y<\tau_x\le1$。在其后放置一片主轴互换、无附加相位的相同元件。求整体强度比和输出归一化状态。若第二片不互换主轴，求整体的差别衰减参数，与第一片比较。

</div>

<div data-mb-exercise="ch05-ex05">

**练习 5.5。** 两个可逆 Jones 矩阵 $T_1,T_2$ 对所有输入给出同一个 Mueller 矩阵。证明它们只相差一个公共相位。提示：先令 $C=T_2^{-1}T_1$，分别用 $J=I_2$ 和不同方向的纯态检验 $C$。

</div>
