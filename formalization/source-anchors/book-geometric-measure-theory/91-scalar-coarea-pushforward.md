# #h-bc93fe999576a7a0 非临界推前测度

推论 #h-850db7c90504ac77（非临界体积的推前密度）：对非负 Borel 权重 $a$，定义测度
$\mu=f_*(a\,\mathbf1_{R_f}\,\mathcal L^d)$，即 $\mu(B)=\int_{R_f\cap f^{-1}(B)} a\,d\mathcal L^d$。则对任意 Borel 集 $B\subseteq\mathbb R$，
$$
\mu(B)=\int_B \rho(t)\,dt,\qquad
\rho(t)=\int_{\Sigma_t\cap R_f}\frac{a(x)}{|\nabla f(x)|}\,d\mathscr H^{d-1}(x).
\tag{9.6}
$$

**证明。** 在（9.2）中取非临界部分的权重 $g(x)=a(x)\mathbf1_B(f(x))/|\nabla f(x)|$，其余地方取零。左侧梯度相消，正好是 $\mu(B)$；右侧指示函数在每个水平集上等于 $\mathbf1_B(t)$。这给出密度表示。若 $a$ 在 $C_f$ 上也承载体积，未限制在 $R_f$ 的推前还须另加这部分，不能用除法处理。例如一片有正体积的平坦区域可在同一高度形成点质量。
