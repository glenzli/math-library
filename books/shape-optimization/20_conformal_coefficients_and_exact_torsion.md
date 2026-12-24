# 第二十章　不解网格：怎样从共形映射的系数算出扭转刚度

第八章证明了同面积的圆盘使扭转刚度最大，第九章则告诉我们边界哪一段向外移动最划算。这两种结论都不是一个直接的算值工具：给出一张带波纹的截面，仍然要找到 Poisson 解才知道亏了多少。若截面恰由单位圆盘的全纯单叶映射给出，可把域拉回圆盘，让非均匀源项恰好成为一个显式拉普拉斯量。边界只需作调和延拓，最终的算值甚至可以化成两个有限系数和。

## 20.1　Poisson 源拉回后变成什么

用第八章的记号，$u$ 在 $\Omega$ 上满足 $-\Delta u=1$、$u=0$ 于边界，$\mathcal T(\Omega)=\int_\Omega u=\int_\Omega|\nabla u|^2$。令 $\mathbb D=\{|z|<1\}$，设全纯多项式
$$
\phi(z)=\sum_{n=0}^N a_n z^n
$$
在闭圆盘上单射，且 $\phi'$ 在闭圆盘上不消失；取 $\Omega=\phi(\mathbb D)$。这些充分条件给出光滑截面，不包含有尖点或边界折回的情形。用复平面视作二维直角坐标平面，定义 $U=u\circ\phi$ 与 $V(z)=|\phi(z)|^2$。

**命题 20.1（圆盘上的显式解）。** 令 $H$ 为边界函数 $|\phi(e^{\mathrm i\theta})|^2$ 的调和延拓，则
$$
U=\tfrac14(H-V),\qquad
|\Omega|=\pi\sum_{n\geq1}n|a_n|^2,\qquad
\mathcal T(\Omega)=\tfrac1{16}\left[
     \int_{\mathbb D}|\nabla V|^2-\int_{\mathbb D}|\nabla H|^2\right].
\tag{20.1}
$$

**证明。** Cauchy–Riemann 方程给拉回后的方程 $-\Delta U=|\phi'|^2$，而 $\Delta V=4|\phi'|^2$，所以 $U=(H-V)/4$ 满足零边值和方程，唯一性确定解。面积是 $\int_{\mathbb D}|\phi'|^2$；对导数的单项式用圆盘上的角正交和径向积分即得系数和。又因共形微分是旋转乘模长 $|\phi'|$，Dirichlet 能量变换时的梯度因子与面积因子恰抵消，所以 $\mathcal T=\int_\mathbb D|\nabla U|^2$。$\nabla H$ 与 $\nabla(V-H)$ 在积分中正交：分部积分用到 $\Delta H=0$ 与 $V-H$ 的零边值。因此展开 $\nabla V=\nabla H+\nabla(V-H)$ 即给最后一式。证毕。

这里的面积因子**不能**在直接积分 $\int_\mathbb D U|\phi'|^2$ 时扔掉；省掉它是因为改算共形不变的能量。若把刚度换成 $\int_\Omega u^2$，同一简化并不成立。

## 20.2　没有未知边界函数的系数公式

令 $c_n=[z^n]\phi(z)^2$ 表示平方后的全纯系数，令
$$
d_k=\sum_{j\geq0}a_{j+k}\overline{a_j}\quad(k\geq0),\qquad
d_{-k}=\overline{d_k}.
$$
约定超出次数的 $a_j$ 为零。$d_k$ 就是边界上 $V$ 的 Fourier 系数。

**定理 20.1（扭转刚度的有限系数算式）。** 在以上多项式映射假设下，
$$
\mathcal T(\Omega)=\frac{\pi}{16}\sum_{n\geq1}n|c_n|^2
                   -\frac{\pi}{4}\sum_{k\geq1}k|d_k|^2 .
\tag{20.2}
$$

**证明。** $|\nabla V|^2=4|\phi|^2|\phi'|^2=|(\phi^2)'|^2$；按面积公式同样的单项式积分，它的能量是 $\pi\sum_{n\geq1}n|c_n|^2$。延拓 $H=d_0+\sum_{k\ne0} d_k r^{|k|}e^{\mathrm i k\theta}$，用 Green 恒等式把它的能量写为边界上的 $\int H\,\partial_r H\,d\theta$，得 $2\pi\sum_{k\ne0}|k||d_k|^2=4\pi\sum_{k\geq1}k|d_k|^2$。将这两项代入 (20.1) 即可。证毕。

第一项看映射本身的卷积平方，第二项看一个带共轭的边界相关；任何一项单独读都不具有完整的平移不变性。比如 $a_0\ne0$ 的平移圆盘，正能量与负修正都随 $a_0$ 变化，但它们的差完全不变。第八章的面积上界可作算值的独立检查；这里没有用系数公式重新假定任何一个分项都在圆盘处最大。

## 20.3　单一角向波纹的精确亏量

取 $\phi(z)=s(z+\varepsilon z^{m+1})$，$m\geq1$、$\varepsilon$ 为实数。若 $(m+1)|\varepsilon|<1$，因为在闭圆盘 $|z^{m+1}-w^{m+1}|\leq(m+1)|z-w|$，可以直接证明单射和导数不消失。面积精确固定为 $\pi R^2$ 时，取 $s^2=R^2/(1+(m+1)\varepsilon^2)$。

**例 20.1（精确比较等面积的多项式波纹）。** $\phi^2$ 的非零非恒定项在次数 $2,m+2,2m+2$，系数分别为 $s^2,2s^2\varepsilon,s^2\varepsilon^2$；正阶的 $d_k$ 仅有 $d_m=s^2\varepsilon$。代入 (20.2) 得
$$
\frac{\mathcal T(\phi(\mathbb D))}{\pi R^4/8}
=\frac{1+4\varepsilon^2+(m+1)\varepsilon^4}
       {(1+(m+1)\varepsilon^2)^2}.
\tag{20.3}
$$
当 $m\geq2$，固定 $m$ 时归一化亏量从 $2(m-1)\varepsilon^2$ 开始；而 $m=1$ 的亏量是 $2\varepsilon^4/(1+2\varepsilon^2)^2$，到二阶还看不到。它并未成为另一个圆盘：二阶零方向提示一阶移动像平移，实际变形更高阶的部分仍可辨识。下一章将从边界问题本身证明这个差别，而不依赖先找到共形映射。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1（同一块圆盘只是换了中心）。** 对 $\phi(z)=a+bz$、$b\ne0$，计算 (20.2) 的两项。显示平移量 $a$ 在哪里消去。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2（两种角向波纹同时出现）。** 设 $\phi(z)=z+\alpha z^2+\beta z^3$、$\alpha,\beta$ 为实数，并满足 $2|\alpha|+3|\beta|<1$。求面积与精确扭转刚度；在归一到相同面积之后指出最低阶的亏量来自哪种扰动。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3（改变圆盘参数不该改变答案）。** 用系数公式验证预复合旋转 $z\mapsto e^{\mathrm i\theta_0}z$ 不改变刚度。再验证像域的整体缩放与旋转 $\phi(z)\mapsto s e^{\mathrm i\theta_0}\phi(z)$、$s>0$，给预期的面积与刚度因子。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4（二阶看不出亏量的精确例）。** 取 $m=1$ 并严格固定面积。计算 $\mathcal T$ 相对于圆盘的首个非零亏量，解释为何不与 Saint-Venant 的等号唯一性矛盾。

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5（把刚度读成静态流量）。** 令 $m=2,\varepsilon=1/5$，且面积与同半径目标圆盘一致。对两根这种截面的平直刚性流道，以同黏度牛顿流体作充分发展无滑移的稳态流，求同一压力梯度下流量比，以及相同体积流量时的压力梯度比。

</div>
