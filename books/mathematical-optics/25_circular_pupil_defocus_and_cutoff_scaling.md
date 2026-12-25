# 第二十五章　圆孔离焦时，接近截止的条纹为何又接近理想反差比例

略微拨动焦点会降低很多频率的反差。不过，只比较同频率下离焦与合焦的传递比例时，结果不一定是频率越高比例越低：快到截止时，光瞳仅剩一小片区域可以重叠，区域内的离焦相位差反而彼此接近。这只能说明相对比例恢复，不能说极细的条纹重新变清楚，因为能为它提供信号的重叠面积也快没有了。

## 25.1　把二维离焦相关积分化成一维

使用[第二十四章](24_pupil_phase_variance_and_small_aberration_transfer.md)的标量非相干摄影模型。取均匀圆瞳 $\{|\boldsymbol x|\le R\}$，$R>0$，二次离焦相位 $\beta|\boldsymbol x|^2$，其中 $\beta\in\mathbb R$ 的单位为弧度除以长度平方。瞳面位移长度为 $d=\lambda F|\boldsymbol\nu|$（$\lambda$ 是波长，$F$ 是该模型的焦距，$\boldsymbol\nu$ 为像面空间频率）。令 $H_\beta(d)$ 为归一化光学传递函数，$H_0(d)$ 为无离焦值。

圆瞳和相位关于旋转不变，故可把位移安排在横轴。对 $0\le d<2R$ 写 $u=x+d/2$、$a=R-d/2$。两圆在以中点为原点的坐标下给约束
$$
                 |u|\le a,\qquad |y|\le\sqrt{R^2-(|u|+d/2)^2}.
$$
因为 $\max(|u-d/2|,|u+d/2|)=|u|+d/2$，这恰是同时通过两个圆的条件。横向相位差为
$\beta[(u-d/2)^2-(u+d/2)^2]=-2\beta du$，且与 $y$ 无关。对 $y$ 积分，再用重叠权重的偶性消去正弦项，得到
$$
 \begin{aligned}
     H_0(d)&=\frac{4}{\pi R^2}\int_0^a\sqrt{R^2-(u+d/2)^2}\,du,\\
     C_\beta(d):=\frac{H_\beta(d)}{H_0(d)}
       &=\frac{\int_0^a\sqrt{R^2-(u+d/2)^2}\cos(2\beta du)\,du}
                          {\int_0^a\sqrt{R^2-(u+d/2)^2}\,du}.
 \end{aligned}
 \tag{25.1}
$$
这是一条实值带符号的传递比例，MTF 相对值是 $|C_\beta(d)|$。在 $d=0$ 处比例为一。对 $d\ge2R$，重叠面积为零，$H_\beta=H_0=0$，不再定义比例。

设 $U_d$ 服从 $[0,a]$ 上以 $\sqrt{R^2-(u+d/2)^2}$ 归一化的概率密度。因为 $1-\cos z\le z^2/2$，(25.1) 立刻给
$$
              0\le 1-|C_\beta(d)|\le 1-C_\beta(d)
                        \le 2\beta^2d^2\,\mathbb E U_d^2.
 \tag{25.2}
$$
这条界适用于任意 $\beta$。若 $2|\beta|da\le\pi/2$，余弦在几乎整个积分区为正，比例也正，此时符号不会影响 MTF。近零位移时，$\mathbb E U_d^2\to R^2/4$：把被积权重补零到 $[0,R]$ 后用控制收敛，极限矩就是均匀圆盘任一坐标的二阶矩。由极坐标计算均匀圆盘的径向平方均值为 $R^2/2$，对称性将其平均分给两个轴。若 $\beta$ 固定，则统一 Taylor 展开 $\cos(2\beta du)$ 得
$$
                        1-C_\beta(d)=\tfrac12\beta^2R^2d^2+o(d^2)
                               \quad(d\downarrow0).
 \tag{25.3}
$$

## 25.2　截止附近的缩放与实际传递量

令 $d\uparrow2R$，即 $a\downarrow0$，在 (25.1) 中令 $u=at$。权重变为
$$
            \sqrt{R^2-(at+R-a)^2}=\sqrt a\,\sqrt{1-t}\sqrt{2R-a(1-t)} .
$$
因此 $U_d/a$ 的密度逐点并按 $L^1$ 趋于 $\tfrac32\sqrt{1-t}$（$0\le t\le1$）；控制收敛适用是因为归一化前提走 $\sqrt a$ 后，剩余权重有积分为正的极限且统一有界。相应二阶矩为
$$
        \frac{\mathbb E U_d^2}{a^2}\longrightarrow
         \frac{\int_0^1 t^2\sqrt{1-t}\,dt}{\int_0^1\sqrt{1-t}\,dt}
          =\frac{8}{35}.
$$
最后的比值可用 $v=1-t$ 展开 $(1-v)^2$ 后逐项积分。结合余弦展开（这里 $|\beta| d a\to0$），得到
$$
   H_0(d)=\frac{8\sqrt{2R}}{3\pi R^2}\,a^{3/2}(1+o(1)),\qquad
   1-C_\beta(d)=\tfrac{16}{35}\beta^2 d^2 a^2+o(a^2).
 \tag{25.4}
$$
对固定离焦，$C_\beta(d)\to1$，然而 $H_\beta(d)\sim H_0(d)\to0$。反差比例和绝对反差读数虽然来自同一个积分，却不能混在一起。

若在一列不同的数学实验中让 $\beta$ 也随 $d$ 变化，使 $2\beta da\to\kappa\in\mathbb R$，同一变量替换和控制收敛给
$$
                  C_\beta(d)\longrightarrow
                         \frac32\int_0^1\sqrt{1-t}\cos(\kappa t)\,dt .
 \tag{25.5}
$$
因此固定离焦只对应 $\kappa=0$；要让很薄的重叠区还保留有限的相位差变化，就需要在这组比较实验中增大离焦，不能把 (25.4) 的小相位结论当成对任意 $\beta$ 的一致恢复。

**例：把位移选为瞳孔半径。** 取 $d=R$，则 $a=R/2$。在 $2|\beta|R(R/2)\le\pi/2$ 时，传递与无相位模型同号，(25.2) 给出 $1-C_\beta(R)\le\beta^2R^4/2$。若在同一瞳孔、同一 $\beta$ 下改看 $d$ 极接近 $2R$，该亏量降到二阶 $a^2$。但从 (25.4) 看，截止处的无离焦传递本身就按 $a^{3/2}$ 消失。选取哪个频段来评价“对焦好”，需要另设一个具体读数；[下一章](26_weighted_contrast_focus_and_aberration_projection.md)将给出可计算的一种选择。

## 习题

<div data-mb-exercise="ch25-ex01">

**25.1　旋转和离焦符号。** 用 (25.1) 验证圆孔的传递比例不依赖位移方向，也不能用这一比例区分 $\beta$ 和 $-\beta$。这个结论依赖什么对称性？

</div>

<div data-mb-exercise="ch25-ex02">

**25.2　对接近截止的相对亏量给不依赖积分的界。** 从 $U_d\le a$ 和 (25.2) 得到一个显式界。对于固定非零 $\beta$，用 (25.4) 比较此界的二阶常数与实际二阶常数。

</div>

<div data-mb-exercise="ch25-ex03">

**25.3　中心坐标平方矩。** 直接用极坐标证明半径 $R$ 的均匀圆盘的横坐标二阶矩为 $R^2/4$；再从 (25.1) 推出 (25.3)。

</div>

<div data-mb-exercise="ch25-ex04">

**25.4　截止尺度的全函数。** 写 $C_\infty(\kappa)$ 为 (25.5) 右端。求其在 $\kappa=0$ 的二阶展开，核对它与 (25.4) 中的系数一致。

</div>

<div data-mb-exercise="ch25-ex05">

**25.5　尝试保住归一化比例的一半。** 若只要求 $|C_\beta(d)|\ge1/2$，用 (25.2) 得到关于 $|\beta|da$ 的一个充分条件。即使这个条件成立，为什么仍不能断言接近 $d=2R$ 时 $|H_\beta(d)|\ge1/2$？

</div>

[查看习题解答](SOLUTIONS.md#第二十五章)
