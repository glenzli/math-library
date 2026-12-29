# #h-c13c8733315cd6db 静态薄透镜的投影 Poisson 方程

命题 #h-d67bd546a63247e5（式 23.1）。在欧氏静态模型令 $\xi=D_d\theta$、$\Sigma(\xi)=\int_{\mathbb R}\rho(\xi,z)\,dz$、$\Sigma_{\rm crit}=c^2 D_s/(4\pi G D_dD_{ds})$，并令 $\kappa(\theta)=\Sigma(D_d\theta)/\Sigma_{\rm crit}$。若三维 Poisson 方程为 $\Delta\Phi=4\pi G\rho$，允许将横向二阶导数移入实际相对势积分，且轴向一阶导数在两端趋于零，则 @h-d799862e107689fd 的真实角势满足
$$
\Delta_\theta\psi=\frac{2 D_dD_{ds}}{c^2D_s}
 \int_{\mathbb R}(4\pi G\rho(D_d\theta,z)-\partial_z^2\Phi(D_d\theta,z))\,dz
 =2\kappa(\theta).
$$
轴向二阶项的实线积分由两个端值相消。投影会聚由角势的 Laplace 算子决定，从相同会聚仍可得到相差一个非零线性谐和项的角势。
