# 第一章　两模酉变换与 Fock 空间

一个光子可以处在两个路径的叠加态里。分别去数两条路径的光子，这个叠加可以与两者各占一半的统计混合给出同样的读数。若在计数前先将两条路径作酉混合，态中的相对相位就会影响两个输出的概率。

把这个过程从一光子扩展到多光子时，不能只记录某个路径的进入概率。必须将同一个一粒子变换提升到对称张量空间，才能保留随后会相加的复振幅。

## 1.1 两个路径与玻色 Fock 的记号

令路径空间 $K=\mathbb C^2$，取正交归一基 $e_1,e_2$，内积在第二变量上线性。采用玻色 Fock 空间
$$
\mathcal F_s(K)=\bigoplus_{n=0}^\infty \operatorname{Sym}^n K,
\qquad \operatorname{Sym}^0K=\mathbb C|0\rangle.
$$
这里 $|0\rangle$ 为单位真空，$\operatorname{Sym}^n K$ 为 $K^{\otimes n}$ 中粒子指标置换不变的子空间。各粒子数扇区彼此正交。物理输入由归一化态或密度矩阵给出。计数概率由对应占据数子空间的正交投影按 Born 规则计算。

沿用《自由标量量子场的数学》第三章的创建算子和归一化占据数约定。写 $P_s^{(n)}$ 为对称子空间投影，创建算子 $a^\dagger(f)$ 从第 $n$ 扇区送到第 $n+1$ 扇区，其作用是 $\sqrt{n+1}P_s^{(n+1)}(f\otimes\cdot)$，并关于 $f$ 线性。令 $a_i^\dagger=a^\dagger(e_i)$，则
$$
|n_1,n_2\rangle=
\frac{(a_1^\dagger)^{n_1}(a_2^\dagger)^{n_2}}{\sqrt{n_1!n_2!}}|0\rangle,
\qquad n_1,n_2\in\mathbb N_0 .
$$
这是相应扇区的归一化占据数基态。后面涉及创建算子的等式统一在有限粒子向量的代数直和上使用。列向量约定为 $Ue_j=\sum_iU_{ij}e_i$，其中 $j$ 是输入路径，$i$ 是输出路径。

## 1.2 一粒子酉矩阵怎样作用于各粒子数

对 $U\in U(2)$，定义其二次量子化
$$
\Gamma(U)=\bigoplus_{n=0}^\infty U^{\otimes n}\big|_{\operatorname{Sym}^n K},
$$
其中第零项为真空上的恒等算子。这里的理想无损分束器就是由某个这样的 $U$ 给出的路径变换。总光子数在每个扇区内保持不变。

**命题 1.1（酉提升和创建算子协变性）。** $\Gamma(U)$ 在整个 Fock 空间上为酉算子。对 $U,V\in U(2)$，有 $\Gamma(UV)=\Gamma(U)\Gamma(V)$。对任意 $f\in K$，在有限粒子向量上，
$$
\Gamma(U)a^\dagger(f)\Gamma(U)^*=a^\dagger(Uf).
$$

**证明。** $U^{\otimes n}$ 对各张量因子作用相同，因此与各置换交换，保留对称子空间。其逆 $(U^*)^{\otimes n}$ 也有同样性质，故每个限制算子均酉。取直和后，平方范数是各扇区平方范数的和，所以直和等距且逆为 $\Gamma(U^*)$。张量积的乘法逐因子进行，故得复合公式。对 $\psi_n\in\operatorname{Sym}^n K$，利用 $U^{\otimes(n+1)}$ 与 $P_s^{(n+1)}$ 交换，
$$
U^{\otimes(n+1)}\sqrt{n+1}P_s^{(n+1)}(f\otimes\psi_n)
=\sqrt{n+1}P_s^{(n+1)}(Uf\otimes U^{\otimes n}\psi_n).
$$
这给出逐扇区的交换关系，进而得到创建算子公式。$\square$

因此，对占据数态扩展多光子变换时，可以把每个创建算子换成 $\sum_iU_{ij}a_i^\dagger$，再保留其原有归一化系数和固定真空。若 $U$ 乘以共同相位 $\mathrm e^{\mathrm i\chi}$，这个相位在 $n$ 光子扇区乘成 $\mathrm e^{\mathrm i n\chi}$。单一扇区里的此因子是整体相位，跨光子数的叠加态则可累积扇区之间的相对相位。

## 1.3 一个实分束矩阵及其相位约定

取 $0\le\eta\le1$，并固定实矩阵
$$
B_\eta=\begin{pmatrix}
\sqrt\eta&\sqrt{1-\eta}\\
\sqrt{1-\eta}&-\sqrt\eta
\end{pmatrix}.
$$
两列分别为两种输入的一光子输出，它们的平方范数都是一，内积为零。$\eta=1/2$ 时称为均衡分束。对应的矩阵常写成带虚数反射幅的形式。令 $D=\operatorname{diag}(1,\mathrm i)$，则
$$
DB_\eta D=\begin{pmatrix}
\sqrt\eta&\mathrm i\sqrt{1-\eta}\\
\mathrm i\sqrt{1-\eta}&\sqrt\eta
\end{pmatrix}.
$$
若用输入、输出基的相位重定来改变矩阵写法，态的坐标也相应改变。若把左右的 $D$ 当成在固定基下实际作用于态的变换，左侧 $D$ 给每个输出占据数分量乘一个相位，计数概率保持原值。右侧 $D$ 对指定输入占据数态只给整体相位，对不同占据数间的叠加却可改变输入相位差。以下均使用实矩阵 $B_\eta$ 与固定的列约定。

给均衡矩阵输入
$$
|\psi_\varphi\rangle=\frac1{\sqrt2}\bigl(|1,0\rangle+\mathrm e^{\mathrm i\varphi}|0,1\rangle\bigr).
$$
根据两列相加，两个输出振幅是 $(1+\mathrm e^{\mathrm i\varphi})/2$、$(1-\mathrm e^{\mathrm i\varphi})/2$，所以对应概率为 $\cos^2(\varphi/2)$、$\sin^2(\varphi/2)$。例如 $\varphi=\pi/3$ 时概率为 $3/4,1/4$，而在输入端直接计数，两路径概率均为 $1/2$。

如果改用统计混合 $\rho=(|1,0\rangle\langle1,0|+|0,1\rangle\langle0,1|)/2$，则输出概率是两列平方模的加权平均，各为 $1/2$。初始的两组路径占据统计相同，后续的相干混合将它们区分开来。

## 练习

<div data-mb-exercise="optical-unitary-endpoints">

**练习 1.1.** 对任意 $\eta\in[0,1]$ 验证 $B_\eta$ 是酉矩阵。对输入 $|1,0\rangle$ 求两个输出概率，并说明 $\eta=0$、$\eta=1$ 各自对路径和振幅做了什么。

</div>

<div data-mb-exercise="optical-two-in-one-port">

**练习 1.2.** 对输入归一化态 $|2,0\rangle$，用创建算子展开 $\Gamma(B_\eta)|2,0\rangle$，求三个输出占据数概率。取 $\eta=1/3$ 作一次归一化核对。

</div>

<div data-mb-exercise="optical-occupation-phase">

**练习 1.3.** 令 $U=\operatorname{diag}(\mathrm e^{\mathrm i\alpha},\mathrm e^{\mathrm i\beta})$。求 $\Gamma(U)$ 在 $|n_1,n_2\rangle$ 上的相位，再求它作用于 $(|2,0\rangle+|0,2\rangle)/\sqrt2$ 后两个分量的相对相位。何时变换后的叠加与原叠加仅相差整体相位？

</div>

<div data-mb-exercise="optical-order-of-two-transformations">

**练习 1.4.** 记 $B=B_{1/2}$、$D=\operatorname{diag}(1,\mathrm i)$。分别求 $DB$ 和 $BD$ 对一光子态 $e_1$ 的作用。直接计数能否区分这两种输出？若输出后再作用一次 $B$，重新计算两种计数概率。

</div>

<div data-mb-exercise="optical-common-phase-across-number">

**练习 1.5.** 对 Fock 态 $(|0\rangle+|1,0\rangle)/\sqrt2$ 作用 $\Gamma(-I)$。求变换后的向量和它与原向量的内积。这两态的总光子数统计是否相同？分别指出共同变换在两个光子数扇区上的乘子。

</div>
