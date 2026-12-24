# 第二十章　酉群的热为何不能只给每个特征角做独立扩散

第十二章积分酉矩阵时，特征角之间出现了一个额外的体积权重：两个特征角相近时，共轭能扫到的体积变小。现在把积分问题换成热方程。热量本来在整个酉群上按同一度量扩散，如果初值只看特征值，它当然一直只看特征值；但这不意味着投到特征角的方程只是几个圆周热方程相加。本章从能量积分推出准确的径向算子，然后用交替行列式把体积权消去。这个变换使各角度可以分开作 Fourier 分析，但会换来反对称条件和一个常数位移。

## 20.1 先在整个群上确定尺度

酉群 $\mathrm U(n)$ 的切向量在 $U$ 处写作 $UX$，其中 $X^*=-X$。取度量
$$
g_U(UX,UY)=-\operatorname{Re}\operatorname{tr}(XY).
\tag{20.1}
$$
它正定，因为 $-\operatorname{tr}(X^2)=\operatorname{tr}(X^*X)$。左平移按定义为等距，右平移在平移回单位元时把 $X,Y$ 作同一个酉共轭，迹不变，所以也是等距。体积归一化为 Haar 概率测度 $dU$。取符号 $\Delta=\operatorname{div}\nabla$，即 $-\Delta$ 非负；全文的热方程为 $\partial_t u=\Delta u$，不另乘 $1/2$。

写 $D(\theta)=\operatorname{diag}(e^{i\theta_1},\ldots,e^{i\theta_n})$。光滑类函数 $u$ 满足 $u(VUV^*)=u(U)$；记其对角限制为 $f(\theta)=u(D(\theta))$。群上共轭是等距的，故 $\Delta u$ 也是类函数。正则角是指 $e^{i\theta_j}$ 两两不同，亦即 $D(\theta)$ 的共轭轨道具有最大维数。令 $d\theta/(2\pi)^n$ 表示角环面的归一化测度，并记
$$
W(\theta)=\prod_{j<k}|e^{i\theta_j}-e^{i\theta_k}|^2.
$$
第十二章的 Weyl 积分公式是以 $W(\theta)\,d\theta/[n!(2\pi)^n]$ 积分类函数的对角限制。

**命题 20.1（带权散度给出径向部分）。** 在正则角处，$\Delta u$ 的对角限制是
$$
L_{\mathrm{rad}} f
=\frac1W\sum_{j=1}^{n}\partial_{\theta_j}\big(W\partial_{\theta_j} f\big)
=\sum_{j=1}^n \partial_{\theta_j}^2 f
 +\sum_{j<k}\cot\!\left(\frac{\theta_j-\theta_k}{2}\right)
       (\partial_{\theta_j}-\partial_{\theta_k}) f .
\tag{20.2}
$$

**证明。** 在 $D$ 点，沿一个共轭轨道的切向量为 $[Y,D]$。左平移回单位元得到 $D^*YD-Y$，它没有对角元素；因特征值互异，每个非对角的斜 Hermitian 方向都可由此取得。按（20.1），它们正交于对角斜 Hermitian 矩阵。角方向的切向量 $D\,iE_{jj}$ 两两正交且长为一，这里的 $E_{jj}$ 是第 $j$ 个对角矩阵单位。$u$ 在轨道方向导数为零，所以两个实值类函数的梯度内积，就等于各角方向一阶导数乘积之和。

对由另一个类函数 $v$ 给出的检验函数 $g(\theta)=v(D(\theta))$，分别在群上和角环面分部积分，得到
$$
\int_{\mathrm U(n)} v\,\Delta u\,dU
=-\frac1{n!}\int \sum_j\partial_{\theta_j}g\,\partial_{\theta_j}f
         \,W\,\frac{d\theta}{(2\pi)^n}
=\frac1{n!}\int g\sum_j\partial_{\theta_j}(W\partial_{\theta_j} f)
          \,\frac{d\theta}{(2\pi)^n}.
$$
在正则角的小邻域，先任取光滑紧支撑检验函数，再在互不相交的置换副本中作同样定义。借助第十二章的正则谱坐标，这样得到一个群上光滑类函数，且可以在支撑外延零。故带权积分等式可在每个这样的邻域检验。因 $W>0$，得（20.2）第一式。最后，用 $|e^{i\theta_j}-e^{i\theta_k}|^2=4\sin^2((\theta_j-\theta_k)/2)$ 求 $\partial_{\theta_j}\log W$，把每对指标合在一起便得第二式。复值情形对实部、虚部分别处理。

坐标上的余切含有极点，不表示群上的热算子发散。若 $f$ 来自群上的光滑类函数，则交换碰撞的一对角度后 $f$ 不变；在共同相位固定时，差方向的导数在碰撞处为零，正好补掉对应的一次极点。整体延拓的值可直接理解为光滑函数 $\Delta u$ 的限制。

## 20.2 Weyl 分母把散度变回平直算子

令
$$
\rho_j=\frac{n+1-2j}{2},\qquad
A_\nu(\theta)=\det\!\big(e^{i\theta_j\nu_k}\big)_{j,k=1}^n,\qquad
\delta(\theta)=A_\rho(\theta).
$$
先在 $\mathbb R^n$ 的角度代表上定义这些函数。将每一行提出 $e^{-i(n-1)\theta_j/2}$，余下的是 Vandermonde 行列式。因此
$$
\delta(\theta)=\prod_{j<k} 2i\sin\!\left(\frac{\theta_j-\theta_k}{2}\right),
\qquad W=|\delta|^2.
\tag{20.3}
$$
每一个角度增加 $2\pi$ 时，$\delta$ 乘 $(-1)^{n-1}$。所以当 $n$ 偶数时，乘 $\delta$ 后的函数不是普通周期函数；它在每个单独角变量上反周期。在 $n$ 奇数时则仍是周期函数。

**命题 20.2（平直变换及常数位移）。** 设 $\Delta_\theta=\sum_j\partial_{\theta_j}^2$。正则角上有
$$
\delta\,L_{\mathrm{rad}} f
=(\Delta_\theta+|\rho|^2)(\delta f).
\tag{20.4}
$$

**证明。** 由（20.3），在每个正则角小邻域 $\delta$ 是固定相位乘以不为零的实函数。因此 $\partial_j W/W=2\partial_j\delta/\delta$。乘积求导给出
$$
\Delta_\theta(\delta f)
=\delta\Delta_\theta f+2\sum_j(\partial_j\delta)(\partial_j f)
  +(\Delta_\theta\delta)f .
$$
展开 $A_\rho$ 的行列式，每一项的频率都是 $\rho$ 的一个置换，平方长度都为 $|\rho|^2$。于是 $\Delta_\theta\delta=-|\rho|^2\delta$，代入即得（20.4）。

变换以后，$\delta f$ 还必须在调换两个角时变号，这是类函数的对称性与 $\delta$ 的交替性共同造成的。退回原函数时不能把每个频率任意相除：需要把这些频率按置换合成一个行列式。下一章正用这个事实推导热核。

本文固定的迹度量可与 [Trinhammer 与 Ólafsson 对酉群 Laplace–Beltrami 算子的推导](https://arxiv.org/abs/math-ph/9901002) 对读；这里从梯度积分只取类函数部分。

## 习题

[查看本章题解](SOLUTIONS.md#第二十章)

<div data-mb-exercise="ch20-ex01">

**练习 20.1。** 在 $n=1$ 情形直接写出度量、径向算子、$\rho$ 与 $\delta$。用其求 $\Delta(e^{im\theta})$。

</div>

<div data-mb-exercise="ch20-ex02">

**练习 20.2。** 在 $n=2$ 情形设 $a=(\theta_1+\theta_2)/2$、$b=(\theta_1-\theta_2)/2$。把 $L_{\mathrm{rad}}$ 写成 $(a,b)$ 微分算子，求 $\delta$ 与 $|\rho|^2$，并在 $\mathbb R^2$ 上验证 $\Delta_\theta\delta=-|\rho|^2\delta$。

</div>

<div data-mb-exercise="ch20-ex03">

**练习 20.3。** 利用径向公式证明 $\mathrm{tr}(U)$ 是 $\Delta$ 特征函数，求其特征值。

</div>

<div data-mb-exercise="ch20-ex04">

**练习 20.4。** 对整数 $m$，在径向公式中计算 $(\det U)^m$ 的 Laplacian。为什么任何由差角产生的余切项都不能改变这个答案？

</div>

<div data-mb-exercise="ch20-ex05">

**练习 20.5。** 取 $u(U)=\operatorname{Re}\mathrm{tr}(U)$。单独把（20.2）中第 $j,k$ 对的余切项化去除法，并求其在两角碰撞时的极限。

</div>
