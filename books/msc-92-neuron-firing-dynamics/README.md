# 神经元放电的动力系统

给一个积分放电模型持续输入，状态可能趋近阈值却一直没有放电，也可能不断越过阈值并重置。即使每个模型神经元都具有同一周期，一个群体每时刻的放电读数也取决于成员在周期中怎样分布。

本册先在漏积分模型中用初达时间计算放电间隔，再把二次积分模型改写为圆周流，最后沿圆周输运一个群体的相位密度。模型用理想阈值或相位穿越来定义单次放电，讨论确定性动力学。需要的先修为单变量微积分、初等常微分方程和概率密度。

1. [输入怎样决定下一次放电时刻](01_leaky_model_and_first_passage.md)
2. [从二次方程到圆周上的放电](02_quadratic_model_and_circle_flow.md)
3. [同一周期怎样产生不同的群体读数](03_phase_density_and_population_flux.md)

[习题解答](SOLUTIONS.md)

## 延伸阅读

本册是 MSC2020 92C20 中神经动力学模型的一个入门。 [MSC2020 分类表，第 213 页](https://msc2020.org/MSC_2020.pdf#page=213)

漏积分发放和二次积分发放的连续动力学背景可以分别参阅《Neuronal Dynamics》的两个小节。 [Integrate-And-Fire Models](https://neuronaldynamics.epfl.ch/online/Ch1.S3.html) · [Quadratic Integrate and Fire](https://neuronaldynamics.epfl.ch/online/Ch5.S3.html)
