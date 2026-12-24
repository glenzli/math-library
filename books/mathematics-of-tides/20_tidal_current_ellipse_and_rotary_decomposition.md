# 第二十章　一个频率的潮流为什么会在速度平面上画出椭圆

第二章把一个地点的水位序列拆成多个正弦谐波；但水平潮流有东西和南北两个分量。同一个频率下，这两个分量的振幅和相位可能不同：流速方向有时沿同一条线往复，有时则在一个周期里持续旋转。为了说明这两种运动之间的全部可能性，本章把单频流速写成速度平面中的椭圆，并将它精确分解为两个反向转动的圆。这种表示也能区分椭圆形状、旋转方向和时间相位，而它们不一定都能由同一类统计量识别。

## 20.1 单频二维流速的矩阵形式

在固定地点，已从两个水平流速分量中分离出同一个正角频率 $\omega>0$ 的分潮。用第一坐标朝东、第二坐标朝北的右手平面坐标，并选择复时间因子 $e^{-\mathrm i\omega t}$（与第四章的一种模态记号一致）。设
$$
 u(t)=\operatorname{Re}(Ue^{-\mathrm i\omega t}),\qquad
 v(t)=\operatorname{Re}(Ve^{-\mathrm i\omega t}),
$$
其中 $U,V\in\mathbb C$ 为复振幅。令 $\theta=\omega t$，矩阵
$$
 M=\begin{pmatrix}\operatorname{Re}U&\operatorname{Im}U\\
 \operatorname{Re}V&\operatorname{Im}V\end{pmatrix}.
$$
则二维速度列向量 $(u(t),v(t))^{\mathsf T}=M(\cos\theta,\sin\theta)^{\mathsf T}$。例如 $U=a+\mathrm ib$ 的实部表达为 $a\cos\theta+b\sin\theta$，与第二章同频率的两列实系数一致。

**命题 20.1（椭圆半轴与有向面积）。** 记 $s_1\ge s_2\ge0$ 为 $M$ 的奇异值。单频速度轨迹的长、短半轴长度为 $s_1,s_2$，允许退化成线段或零点。若 $M$ 可逆，速度向量随时间正向旋转的方向由 $\det M$ 决定：正值为逆时针，负值为顺时针。一个周期上的有向面积为 $\pi\det M$。

**证明。** 单位圆通过实矩阵线性映射得到椭圆；对 $M$ 作奇异值分解，右边正交变换保持圆不变，左边正交变换只转动或反射主轴，中间两个伸缩量就是半轴。若某奇异值为零，椭圆相应退化。对于有向面积，记 $r(t)=M(\cos\theta,\sin\theta)^{\mathsf T}$，则
$$
 \det(r(t),\dot r(t))
 =\omega\det M\det\begin{pmatrix}\cos\theta&-\sin\theta\\\sin\theta&\cos\theta\end{pmatrix}
 =\omega\det M .
$$
可逆时 $r$ 不过原点，所以上式的符号给出极角随时间增加还是减少。由平面闭曲线的有向面积公式
$$
 \frac12\int_0^{2\pi/\omega}(u\dot v-v\dot u)dt
 =\pi\det M .
$$
退化情形面积为零，不能用此符号给出严格的旋转方向。

注意这里的椭圆由速度端点而非水粒子的位置画出。对于只含此单频分量、没有平均流且速度不随空间改变的运动，积分才会给相应的位移轨迹；一般空间变化的海流不能单凭固定站点速度椭圆推断水粒子的路径。

## 20.2 正向和反向旋转成分

将水平速度组合成一个复数 $w(t)=u(t)+\mathrm i v(t)$，把两个实部展开后得
$$
 w(t)=C_+ e^{\mathrm i\omega t}+C_-e^{-\mathrm i\omega t},
 \qquad
 C_+=\frac{\bar U+\mathrm i\bar V}{2},\quad
 C_-=\frac{U+\mathrm iV}{2}.
 \tag{20.2}
$$
其中正旋转的 $e^{\mathrm i\omega t}$ 在约定坐标中逆时针，负旋转的 $e^{-\mathrm i\omega t}$ 顺时针。两系数一般不是彼此的共轭：$w$ 本身不是实值信号，而是组合了两个不同实分量的复值信号。

**定理 20.2（旋转振幅与带符号短半轴）。** 设 $r_+=|C_+|$、$r_-=|C_-|$，则潮流椭圆长半轴及带符号短半轴分别为
$$
 A=r_++r_-,\qquad B=r_+-r_- .
 \tag{20.3}
$$
无符号的短半轴长度是 $|B|$；当 $B\ne0$ 时，其符号给出旋转方向，$B>0$ 为逆时针，$B<0$ 为顺时针。若 $r_+,r_->0$，设 $C_\pm=r_\pm e^{\mathrm i\alpha_\pm}$，则
$$
 w(t)=e^{\mathrm i\alpha}\big[A\cos(\omega t+\delta)+\mathrm iB\sin(\omega t+\delta)\big],
 \qquad \alpha=\tfrac12(\alpha_++\alpha_-),\quad
 \delta=\tfrac12(\alpha_+-\alpha_-).
 \tag{20.4}
$$
这里长轴方向是 $\alpha$（模 $\pi$）；而 $\delta$ 是选定时间零点下的相位。当一个旋转分量为零而另一个非零时，轨迹为圆，长轴方向不能唯一指定。

**证明。** 将两个非零系数的极坐标表示代入 (20.2)，提出 $e^{\mathrm i\alpha}$ 后恰有
$$
 r_+e^{\mathrm i(\omega t+\delta)}+r_-e^{-\mathrm i(\omega t+\delta)}
 =(r_++r_-)\cos(\omega t+\delta)+\mathrm i(r_+-r_-)\sin(\omega t+\delta).
$$
故在旋转坐标中就是横半轴 $A$、竖半轴带符号长度 $B$ 的椭圆，且 $A\ge|B|$，给出几何方向和转向。若 $r_+=r_->0$，短半轴为零、轨迹沿长轴往复，不存在严格的旋转方向。若只有一个非零系数则原表达 (20.2) 本身就是绕原点的一个圆，公式 (20.3) 的两个半轴绝对值相等；两个都为零则流速恒零。将一个极角的表示改变 $2\pi$ 会相应改变 $\alpha$ 和 $\delta$ 的表示，但不会改变轨迹及长轴所在的直线。

**例 20.3（线段、椭圆和圆）。** 设 $u(t)=a\cos\theta$、$v(t)=b\sin\theta$，其中 $a,b>0$。$U=a,V=\mathrm i b$，故 $C_+=(a+b)/2$、$C_-=(a-b)/2$。若 $a>b$，得到 $A=a,B=b$；若 $b>a$，得到 $A=b,B=a$，长轴转到南北方向。$a=b$ 时负旋转分量为零，轨迹为逆时针圆；若改为 $v(t)=-b\sin\theta$，转向变成顺时针。若 $b=0$，两个分量等模，轨迹只是东西方向线段。

## 20.3 协方差、平均动能和转向信息

记一个完整周期 $2\pi/\omega$ 上的平均为 $\langle\cdot\rangle_t$。由于 $\langle\cos^2\theta\rangle_t=\langle\sin^2\theta\rangle_t=1/2$、$\langle\cos\theta\sin\theta\rangle_t=0$，且两个分潮信号的周期均值均为零，有
$$
 \Gamma=\left\langle
 \begin{pmatrix}u\\v\end{pmatrix}(u,v)
 \right\rangle_t=\frac12MM^{\mathsf T}.
 \tag{20.5}
$$
所以速度二阶矩的本征值为 $A^2/2,B^2/2$；当二者不同，较大本征值的本征向量确定长轴直线。另一方面，速度平方均值满足
$$
 \langle u^2+v^2\rangle_t
 =\operatorname{tr}\Gamma
 =\frac{A^2+B^2}{2}=r_+^2+r_-^2 .
 \tag{20.6}
$$
在仅考虑单位质量水平速度时，平均动能为 (20.6) 的一半。

仅由 $\Gamma$ 不能判别旋转方向：将时间反向，$M$ 的第二列乘以 $-1$，协方差矩阵保持不变，而行列式符号反转。因此要区分顺时针和逆时针，需要保留原始时间顺序或两分量的复相位关系。一个直接的不丢方向的量为
$$
 \langle u\dot v-v\dot u\rangle_t
 =\omega\det M=\omega(r_+^2-r_-^2)
 =\omega A B.
$$
由 (20.2) 可核对 $\det M=\operatorname{Im}(\bar U V)=r_+^2-r_-^2$。与 (20.6) 一起，这个量不仅区分方向，也确定两个旋转分量的模平方各自大小。使用不规则采样或有限个非整周期观测时，上述正交平均恒等式未必直接成立；可以先按第二章拟合单频系数，再用这些精确代数公式计算椭圆量。

## 20.4 习题

<div data-mb-exercise="ch20-ex01">

**20.1** 给定 $u=2\cos(\omega t)$、$v=\sin(\omega t)$，计算 $U,V,C_+,C_-$、长短半轴和有向面积。

</div>

<div data-mb-exercise="ch20-ex02">

**20.2** 给定 $u=\cos(\omega t)$、$v=-2\sin(\omega t)$，计算两个旋转分量、带符号短半轴以及椭圆旋转方向。

</div>

<div data-mb-exercise="ch20-ex03">

**20.3** 若 $U=1+\mathrm i$、$V=2+2\mathrm i$，证明速度只沿一条固定方向往复，求线段的半长度、方向和协方差矩阵。

</div>

<div data-mb-exercise="ch20-ex04">

**20.4** 给定 $C_+=2e^{\mathrm i\pi/3}$、$C_-=e^{\mathrm i\pi/6}$。求长、短半轴、长轴方向及式 (20.4) 的相位 $\delta$，并写出 $w(t)$ 的旋转坐标表达式。

</div>

<div data-mb-exercise="ch20-ex05">

**20.5** 比较两个速度信号 $(u,v)=(3\cos\theta,2\sin\theta)$ 及 $(3\cos\theta,-2\sin\theta)$ 的协方差、有向面积和平均动能。哪一个量能看出转向相反？

</div>

[查看习题解答](SOLUTIONS.md#第二十章)
