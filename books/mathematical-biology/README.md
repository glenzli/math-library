# 生命科学的数学模型

以无量纲的小型教学生态模型讲清状态变量和矩阵演化，需线性代数、概率与数列。

当前版本为扩写中的阶段稿。

## 正文

1. [带年龄阶段的离散种群模型](01_stage_structured_populations.md)
2. [连续种群模型、平衡与比较](02_population_models_and_equilibria.md)
3. [两种植物一起长：竞争、共存与初值](03_two_plant_competition_and_coexistence.md)
4. [种群为什么会形成稳定的阶段比例](04_primitive_stage_matrices_and_stable_composition.md)
5. [哪一个生命阶段最能改变长期倍率](05_stage_matrix_sensitivity_and_elasticity.md)
6. [季节轮换与随机丰歉如何改变长期倍率](06_seasonal_products_and_random_growth.md)

7. [拥挤怎样影响下一季：单种种群的饱和与交替](07_discrete_density_response_and_flip_thresholds.md)
8. [只看地面会漏掉种子库：两阶段更新的全局平衡](08_plant_seed_bank_threshold_and_monotone_comparison.md)
9. [植物与食草动物的闭轨和周期平均](09_plant_grazer_closed_orbits_and_period_averages.md)
10. [资源受限时的共存阈值与衰减](10_limited_plant_growth_and_grazer_persistence.md)
11. [植物变多了，食草动物和植物为什么反而更难稳住](11_saturating_grazing_and_local_stability_thresholds.md)
12. [能证明共存收敛的一段参数区，为什么比局部稳定区窄](12_lyapunov_windows_for_saturating_plant_grazer_models.md)
13. [同时沿时间与龄期往前走：植物出生更新与 Euler–Lotka 方程](13_continuous_plant_age_transport_and_euler_lotka.md)
14. [每次清点的总量在变，龄期比例为何能趋稳](14_stable_plant_age_profiles_and_fertility_delays.md)
15. [普通植物斑块的有限占据链与平均吸收时间](15_finite_plant_patch_occupancy_and_absorption_times.md)
16. [占据比例的大数近似及不能交换的长时极限](16_plant_patch_density_limits_and_noncommuting_time_limits.md)
17. [有限片草地组成连通图后，非线性平衡如何确定](17_diffusive_plant_patch_graph_and_logistic_equilibrium.md)
18. [图拉普拉斯变强时，怎样理解零态阈值与均匀化](18_plant_patch_migration_threshold_and_fast_mixing.md)
19. [中性 Wright–Fisher 漂变和固定概率](19_neutral_wright_fisher_drift_and_fixation.md)
20. [中性 Moran 吸收时间与时间尺度](20_neutral_moran_harmonic_absorption_and_time_scales.md)
21. [向过去追踪等机会抽样：谱系分块与 Kingman 合并极限](21_neutral_sampling_ancestral_partitions_and_kingman_limit.md)
22. [随机合并树的高度、总枝长与后裔数分布](22_neutral_random_genealogical_trees_and_branch_size_lengths.md)
23. [中性合并中的随机终止标记与 Ewens 分块分布](23_neutral_marked_coalescence_freezing_and_ewens_partitions.md)
24. [随机标签分块的数目、大小频率与 Poisson 极限](24_ewens_block_counts_factorial_moments_and_poisson_limits.md)

[习题解答](SOLUTIONS.md)

## 继续阅读

与动力系统、经典 ODE、概率和统计建模接续。

[第二章](02_population_models_and_equilibria.md)从三次等间隔密度观测恢复逻辑斯蒂参数，并量化接近平衡时读数误差怎样放大。第三章展开相互竞争的理想植物模型，第四章从本原矩阵推出长期阶段分布。第五章区分单位灵敏度与相对弹性，第六章进一步比较周期季节、随机丰歉下典型轨迹与平均数量的增长率。下列是本书的主线与可继续扩展的方向。

1. 相互作用种群与相平面
2. 年龄结构与长期分布
3. 简单随机种群模型
4. 空间扩散与生态平衡
5. 模型识别与近期生态数学研究

第七章比较单种植物离散增长的饱和与交替反馈；第八章用上下轨道证明带种子库的两阶段非线性全局平衡。

第十一章将饱和摄食的共存阈值与局部失稳阈值分开；第十二章以加权下降量证明全局收敛窗口，并核对边界与散度。

第十五章以有限植物斑块占据链证明吸收时间有限并给精确递推；第十六章区分均值方差修正与确定性方程，建立有限时窗误差和长时极限次序差异。

第十九章建立中性 Wright–Fisher 抽样链、异质度衰减与固定概率；第二十章求中性 Moran 精确调和吸收时间并比较两链的二阶时间尺度。
