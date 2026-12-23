# 第十一章　把场与通量各转九十度：平面棋盘的精确有效值

如果把两种介质排成棋盘，水平方向和竖直方向的测量应当相同。但相同不告诉我们那个数是多少：算术平均、调和平均和几何平均通常互不相等。只凭对称性把矩阵压成一个标量，也没有解掉原来的周期场方程。有没有另一种对称关系，能给标量补上缺的一个方程？

二维中有个特殊操作：把散度为零的位移场转九十度，它就变成无旋的场；把无旋的电场转九十度，则得到无散的位移型向量。这正好交换两种约束，并把系数换成倒数。若棋盘的倒数模式又恰能由相位互换、平移和整体缩放得到，就能不用求出棋盘每一点的场而确定有效值。

## 11.1 低正则下也能交换场的角色

继续用二维环面和第十章的有界正系数。写
$$
J=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad
\operatorname{curl}E=\partial_1 E_2-\partial_2 E_1.
$$
则 $\operatorname{curl}(J D)=\operatorname{div}D$、$\operatorname{div}(J E)=-\operatorname{curl}E$，对分布导数也成立。要把这一代数式用在单胞上，还须知道一个周期无旋场确实能写成「平均加周期梯度」。

**引理 11.1（周期无旋场的分解）。** 若 $U\in L^2(Y;\mathbb R^2)$ 且 $\operatorname{curl}U=0$，则 $U=\langle U\rangle+\nabla w$，其中 $w\in H^1(Y)$ 周期零均值。

**证明。** 用 Fourier 系数处理非零整数频率 $k=(k_1,k_2)$。无旋给 $k_1\widehat U_2(k)-k_2\widehat U_1(k)=0$，所以 $\widehat U(k)$ 平行于 $k$。置
$$
\widehat w(k)=\frac{k\cdot\widehat U(k)}{2\pi i|k|^2}\quad(k\ne0),\qquad \widehat w(0)=0.
$$
其梯度的非零系数正是 $\widehat U(k)$；因 $\sum_k|\widehat U(k)|^2<\infty$ 且非零 $|k|\ge1$，这些系数给 $H^1$ 函数。实场的正负频率共轭使 $w$ 也为实。差 $U-\nabla w$ 只剩零频，即所求平均。

## 11.2 倒数系数不是把矩阵逐项取倒数

**定理 11.2（二维周期对偶）。** 对第十章定义的 $A_a$，
$$
A_{1/a}=J A_a^{-1}J^{\mathsf T}=\frac{A_a}{\det A_a}.
\tag{11.1}
$$

**证明。** 给平均场 $\xi$，取单胞解 $(E,D)$，满足 $\operatorname{curl}E=0$、$\operatorname{div}D=0$ 及 $D=aE$。设 $E'=JD$、$D'=JE$。上面的恒等式给 $\operatorname{curl}E'=0$、$\operatorname{div}D'=0$，且 $D'=(1/a)E'$。由引理，$E'$ 是它的平均加周期梯度，故依第十章唯一性，$(E',D')$ 就是倒数系数单胞解。其平均输入与输出分别是 $JA_a\xi$、$J\xi$，所以 $A_{1/a}JA_a\xi=J\xi$。令 $\xi$ 任意，得到第一个等号。最后，对称矩阵 $A=\begin{pmatrix}u&v\\v&w\end{pmatrix}$ 的逆为 $\begin{pmatrix}w&-v\\-v&u\end{pmatrix}/(uw-v^2)$，代入两个 $J$ 即得第二个等号。

这些关系属于平面标量静态方程。背景可查 [Keller 的对偶工作](https://doi.org/10.1063/1.1704146) 和 [Dykhne 的二维两相论文](https://jetp.ras.ru/cgi-bin/e/index/e/32/1/p63?a=list)；本文证明的是周期单胞结论，既不假定一般随机两相材料有同样对称性，也不把二维的九十度交换照搬进三维。

## 11.3 反相平移给行列式，旋转对称才给整个矩阵

**命题 11.3（相位互换的几何平均）。** 假设 $a$ 只取 $\alpha,\beta>0$，且某个平移把两种相位互换，即对几乎处处有 $a(y+h)=\alpha\beta/a(y)$。则 $\det A_a=\alpha\beta$。若还有一个九十度旋转加平移保持系数不变，则
$$
A_a=\sqrt{\alpha\beta}\,I.
\tag{11.2}
$$

**证明。** 平移改变单胞的起点，不改变有效矩阵：可将解与测试函数平移同样距离，再用周期性保持积分。常数 $\gamma>0$ 倍的系数保持同一个 $w_\xi$，并把平均位移乘 $\gamma$，故 $A_{\gamma a}=\gamma A_a$。由反相平移得 $A_a=\alpha\beta A_{1/a}=\alpha\beta A_a/\det A_a$；因 $A_a$ 可逆，得到行列式。若亦有九十度旋转对称，换坐标给 $A_a=JA_aJ^{\mathsf T}$；平移部分已知无影响。实对称二阶矩阵与九十度旋转交换，只能是标量阵。正定及行列式给标量的正根。

具体取 $Y$ 分成四个半边长小方格，沿对角线同相，另外一对小方格为另一相。横移半个单胞交换两相；绕一个小方格中心转九十度是在周期环面上保持棋盘的旋转加平移。因此 (11.2) 给出了这个棋盘的精确有效值，而不需要假定场在每个小方格内恒定。同样的反相平移也适用于等份平行层，但后者没有转九十度的对称，只有行列式相同，不能把不同的两个主值换成同一个根。

## 习题

<div data-mb-exercise="ch11-ex01">

**练习 11.1。** 若某二维单胞的有效矩阵为 $\begin{pmatrix}3&1\\1&2\end{pmatrix}$，用 (11.1) 求倒数介质矩阵，核对行列式怎样改变。

</div>

<div data-mb-exercise="ch11-ex02">

**练习 11.2。** 取系数一与四各半的平行层。分别对原介质和倒数介质直接使用 (10.3)，再核对定理 11.2。为什么两种主值不都等于二？

</div>

<div data-mb-exercise="ch11-ex03">

**练习 11.3。** 在二维棋盘取相值一与九。用坐标式 $y\mapsto(1/2-y_2,y_1)$（模一）验证九十度旋转加平移保持相位；求有效值，与算术、调和两界比较。

</div>

<div data-mb-exercise="ch11-ex04">

**练习 11.4。** 若 $a$ 具有九十度旋转对称，却没有可用的两相互换假设，证明 $A_a=kI$、$A_{1/a}=k^{-1}I$。仅凭这两个关系，能不能确定原介质 $k$ 的具体数值？

</div>

<div data-mb-exercise="ch11-ex05">

**练习 11.5。** 给平均位移 $\eta$。证明在所有满足 $\operatorname{div}D=0$、$\langle D\rangle=\eta$ 的周期 $L^2$ 场中，$\langle a^{-1}|D|^2\rangle$ 的最小值是 $\eta\cdot A_a^{-1}\eta$。提示：用 $\xi=A_a^{-1}\eta$ 的单胞解，再与给定 $D$ 比较。

</div>

[本章习题解答](SOLUTIONS.md#第十一章)
