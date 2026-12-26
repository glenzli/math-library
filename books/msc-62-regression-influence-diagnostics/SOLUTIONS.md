# 习题解答

## 第一章

<div data-mb-solution="regdiag-01-intercept-deletion-answer" data-mb-for="regdiag-01-intercept-deletion">

**练习 1.1 解。** 设计是四维全一列，故全样本截距是均值 $2$，全样本残差为 $(-2,-2,0,4)^{\mathsf T}$，平方和为 $24$。每一行的杠杆都是 $1/4$。删除第四行后，截距为前三个响应的均值 $2/3$，留一残差为 $6-2/3=16/3$，也等于 $4/(1-1/4)$。

由式（1.2），删后残差平方和为 $24-16/(3/4)=8/3$。两次拟合在每个原设计行上的差为 $2-2/3=4/3$，因此平方位移为 $4(4/3)^2=64/9$。全样本残差均方为 $24/3=8$，参数个数为 1，故 Cook 距离为 $(64/9)/8=8/9$。

</div>

<div data-mb-solution="regdiag-01-rank-loss-answer" data-mb-for="regdiag-01-rank-loss">

**练习 1.2 解。** 前两条记录的拟合值相同，取为它们的均值 $2$。第三条记录可由第二个系数单独调节，拟合值达到 $8$ 时，系数估计为 $(2,6)^{\mathsf T}$。第三个标准坐标向量就是设计的第二列，所以 $Hu_3=u_3$，$h_3=1$。

删去第三行后，两个保留行均为 $(1,0)$。第二个系数不再进入保留行的预测，所有最小解为 $(2,c)^{\mathsf T}$，其中 $c\in\mathbb R$。用这些最小解对第三行作预测，得到 $2+c$，可取任意实数。全样本第三行残差为零，而此时留一预测没有唯一值。

</div>

<div data-mb-solution="regdiag-01-zero-leverage-answer" data-mb-for="regdiag-01-zero-leverage">

**练习 1.3 解。** $A=X^{\mathsf T}X=2$，第三行 $x_3=0$，所以 $h_3=0$。$X^{\mathsf T}y=4$，故 $\widehat\beta=2$，相应的残差为 $(-1,1,4)^{\mathsf T}$。删除第三行后正规方程保持原样，拟合仍为 $\widehat\beta_{(-3)}=2$，于是留一残差为 $4-0=4$，Cook 距离为零。

全样本残差平方和为 $1+1+16=18$，残差自由度为 $3-1=2$，均方为 9。删后只剩前两项，平方和为 $2$，自由度为 $2-1=1$，均方为 2。该行对拟合系数不产生位移，却会改变用来估计误差尺度的平方和。

</div>

<div data-mb-solution="regdiag-01-reparameterization-answer" data-mb-for="regdiag-01-reparameterization">

**练习 1.4 解。** 令 $\gamma$ 为 $XM$ 坐标中的系数，则预测向量 $XM\gamma$ 与原坐标的 $X\beta$ 一一对应，关系为 $\beta=M\gamma$。因 $M$ 可逆，两次变换后的列空间相同，故全样本投影与每行杠杆相同。删掉任一可删行后，$X_{(-i)}$ 与 $X_{(-i)}M$ 也生成同一个列空间。各最小二乘估计满足 $\widehat\gamma=M^{-1}\widehat\beta$、$\widehat\gamma_{(-i)}=M^{-1}\widehat\beta_{(-i)}$。

用删后的估计预测第 $i$ 行时，所谓的新行正是 $x_i^{\mathsf T}M$，所得预测值还是 $x_i^{\mathsf T}\widehat\beta_{(-i)}$，留一残差相同。将两次拟合都预测回原来所有设计行，其差向量保持不变，而全样本残差均方和参数个数也相同，所以 Cook 距离相同。相反，若 $M=2I_p$，任何非零系数欧氏位移在新坐标都减为原来的一半。例如练习 1.1 的第四行对应的截距位移从 $4/3$ 变为 $2/3$。

</div>

<div data-mb-solution="regdiag-01-press-answer" data-mb-for="regdiag-01-press">

**练习 1.5 解。** 每行可删等价于对所有 $i$ 有 $h_i<1$。此时 $0<1-h_i\le1$，因此 $d_i^2=e_i^2/(1-h_i)^2\ge e_i^2$。逐行相加给出 $\mathrm{PRESS}\ge\mathrm{RSS}$。等号成立当且仅当每行都满足 $h_i=0$ 或 $e_i=0$，因为每项差值均非负。

例中截距为 1，残差为 $(-1,0,1)^{\mathsf T}$，各杠杆为 $1/3$。所以 $\mathrm{RSS}=2$，而留一残差为 $(-3/2,0,3/2)^{\mathsf T}$，$\mathrm{PRESS}=9/2$。

</div>

## 第二章

<div data-mb-solution="regdiag-02-intercept-three-answer" data-mb-for="regdiag-02-intercept-three">

**练习 2.1 解。** 纯截距设计的每行杠杆为 $1/3$。全样本均值为 $1$，第三行残差为 $1$，全样本残差平方和为 $2$。由于 $\nu=3-1=2$，全样本残差均方为 1，故 $r_3=1/\sqrt{2/3}=\sqrt{3/2}$。

删除第三行时，前两项围绕均值 $1/2$ 各偏离 $1/2$，删后残差平方和为 $1/2$，自由度为 1，所以 $\widehat\sigma_{(-3)}^2=1/2$。于是
$$
t_3=\frac{1}{\sqrt{(1/2)(2/3)}}=\sqrt3.
$$
对这一固定行，外部参照为自由度 $\nu-1=1$ 的 Student 分布。

</div>

<div data-mb-solution="regdiag-02-one-residual-degree-answer" data-mb-for="regdiag-02-one-residual-degree">

**练习 2.2 解。** $h_i<1$ 使删后的设计仍有秩 $p$，而行数为 $n-1=p$。这是可逆方阵，可以把每个保留响应完全拟合，删后残差平方和为零。全样本只有一个残差方向，按定理 2.1，$\mathrm{RSS}/\sigma^2=Z^2$，且 $Z$ 为标准正态变量。于是 $r_i=Z/|Z|$，以相同概率取 $-1,1$。删后自由度为零，外部尺度无从估计。

例如只拟合截距且有两个不同的响应 3 和 7，均值为 5，残差为 $(-2,2)$。残差均方是 8，各杠杆为 $1/2$，内部尺度为 $\sqrt{8/2}=2$，所以两个内部学生化值为 $-1,1$。删除任一点后只剩一项响应，截距可以恰好取到它。

</div>

<div data-mb-solution="regdiag-02-fixed-mean-shift-answer" data-mb-for="regdiag-02-fixed-mean-shift">

**练习 2.3 解。** 增广设计是 $[X,u_i]$。因为 $h_i<1$，命题 1.2 说明 $u_i$ 不在原列空间中，故增广设计有秩 $p+1$。对任何固定的 $\beta$，取 $\gamma=y_i-x_i^{\mathsf T}\beta$ 可以令第 $i$ 行的残差恰为零，而且保留各行的残差与 $\gamma$ 无关。余下的平方和最小化正是删行后的回归，故 $\beta$ 的这一估计为 $\widehat\beta_{(-i)}$，$\widehat\gamma=d_i$，残差平方和为 $\mathrm{RSS}_{(-i)}$。

在 $\gamma=0$ 时，由式（1.2）和定理 2.1，$d_i=e_i/(1-h_i)$ 的方差为 $\sigma^2/(1-h_i)$，它与删后平方和独立。增广设计的残差自由度为 $n-p-1=\nu-1$，其残差均方恰是 $\widehat\sigma_{(-i)}^2$。用它估计 $\sigma^2$ 后，检验 $\gamma=0$ 的统计量为
$$
\frac{\widehat\gamma}{\widehat\sigma_{(-i)}/\sqrt{1-h_i}}
=\frac{e_i}{\widehat\sigma_{(-i)}\sqrt{1-h_i}}=t_i.
$$

</div>

<div data-mb-solution="regdiag-02-simultaneous-threshold-answer" data-mb-for="regdiag-02-simultaneous-threshold">

**练习 2.4 解。** 每行的阈值为 $(1/20)/6=1/120$。六个值中只有 $1/200\le1/120$，所以报告第一行。在整个模型成立时，每个固定行独自超过异常门槛的概率为 $1/120$。六个事件的并集概率至多为六个边缘概率之和 $1/20$，即便它们互相依赖。这就是命题 2.5 所用的控制。

</div>

<div data-mb-solution="regdiag-02-data-dependent-row-answer" data-mb-for="regdiag-02-data-dependent-row">

**练习 2.5 解。** 只有第一行的设计值为 1，其响应由拟合完全吸收。第 2 至 4 行的杠杆为零，残差就是各自的误差。记 $Z_j=\varepsilon_j/\sigma$，$j=2,3,4$，则它们相互独立且标准正态。删除第二行后，残差平方和由第 3、4 行组成，自由度为 2。删除第三行时保留的是第 2、4 行。所以
$$
t_2=\frac{Z_2}{\sqrt{(Z_3^2+Z_4^2)/2}},\qquad
t_3=\frac{Z_3}{\sqrt{(Z_2^2+Z_4^2)/2}}.
$$
令 $c>0$ 为双侧参照临界值，使 $t_2$ 和 $t_3$ 各自的绝对值超过 $c$ 的概率都为 $\alpha$。在点 $(Z_2,Z_3,Z_4)=(0,L,1)$ 取 $L>c/\sqrt{2}$，则 $|t_2|=0<c$，但 $|t_3|=\sqrt2 L>c$。由连续性，此点附近的一块开区域也满足两项严格不等式。三个坐标的联合正态密度严格为正，这块区域的概率大于零。

因此只报第二行时以概率 $\alpha$ 超过门槛，再把第二行未超过而第三行超过的情况计入后，报告概率严格增加。挑较大绝对值的规则正是对两个超过事件取并，故其无条件报告概率严格超过 $\alpha$。

</div>
