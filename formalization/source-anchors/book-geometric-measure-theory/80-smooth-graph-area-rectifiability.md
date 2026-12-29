# #h-649e5049e70cc7ff 图像面积及整流性

在第一章，$\mathcal H^s$ 以 $\sum_j(\operatorname{diam}U_j)^s$ 计费，没有在前面乘常数。取正整数 $m$，用单位立方体校准这个常数。这里先补上把 Borel 集用于可列可加的依据。设 $\mu=\mathcal H^m$，对距离严格为正的两个集合 $E,F$，当覆盖尺度小于两者距离时，没有任何盖片能同时接触两者。将盖片分开并让尺度趋于零，得到 $\mu(E\cup F)=\mu(E)+\mu(F)$。

推论 #h-aca309df0beed2e7（图像面积及整流性）：对 $C^1$ 映射 $u:U\subseteq\mathbb R^m\to\mathbb R^k$，其图参数 $\Gamma_u(x)=(x,u(x))$ 满足定理 8.4，且
$$
J_m D\Gamma_u(x)=\sqrt{\det\bigl(I_m+Du(x)^{\mathsf T}Du(x)\bigr)} .
\tag{8.5}
$$
若 $u$ 是标量函数，右边简化为 $\sqrt{1+|\nabla u(x)|^2}$。因为在图中第一组坐标保留了 $x$，面积公式不必除去重复的覆盖。

**证明。** 图参数显然单射，其导数第一块是 $I_m$，故满列秩。对导数的两块做 Gram 乘积即为（8.5）。当 $k=1$ 时，$Du^{\mathsf T}Du$ 在 $\nabla u$ 的方向上特征值为 $|\nabla u|^2$，在正交补上为零；若 $\nabla u=0$ 则整个矩阵为零。因此行列式简化如上。

一个集合如果除去 $\mathscr H^m$ 零测集后，可被可数张从 $\mathbb R^m$ 的 Borel 子集出发的 Lipschitz 像覆盖，就称为**可数 $m$ 维整流**。上述光滑图具有这个性质：用可数个闭立方体覆盖参数域，每块导数有界且块是凸的，所以图参数在该块 Lipschitz。这只说明光滑图是整流集的基本例子，不把任意有限面积集合都视作这种图。
